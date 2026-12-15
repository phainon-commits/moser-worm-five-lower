"""Download and verify the locked proof artifacts for the independent seal."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import stat
import struct
import sys
import time
from urllib.error import HTTPError, URLError
from urllib.parse import urlsplit
from urllib.request import HTTPRedirectHandler, ProxyHandler, Request, build_opener
import zlib
from zipfile import BadZipFile, ZIP_DEFLATED, ZIP_STORED, ZipFile

REPOSITORY = "phainon-commits/moser-worm-five-lower"
RUN_ID = 49235954150
HEAD_SHA = "49da1c24c59890fbca5dbb81235ac6d5086060e5"
OWNERS = {"base": 1, **{f"lane-{i:02}": 2 if i in (68, 74) else 1 for i in range(96)}}
NAME = re.compile(r"proof-([12])-(base|lane-[0-9]{2})-(receipt\.json|objects-[0-9]{4}\.zip)")
SHA = re.compile(r"[0-9a-f]{64}")
MAX_OUTER = 500_000_000
MAX_RECEIPT = 64 * 1024**2
BLOCK = 1024**2
REDIRECTS = {301, 302, 303, 307, 308}
RETRY_HTTP = {408, 429, 500, 502, 503, 504}


class SealError(Exception):
    pass


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def require(ok, message):
    if not ok:
        raise SealError(message)


def read_lock(path):
    doc = json.loads(path.read_bytes())
    require(
        doc["repository"] == REPOSITORY and doc["run_id"] == RUN_ID
        and doc["head_sha"] == HEAD_SHA, "unexpected locked run identity"
    )
    groups = {owner: {} for owner in OWNERS}
    seen_ids = set()
    for row in doc["artifacts"]:
        match = NAME.fullmatch(row["name"])
        require(match is not None, "invalid locked artifact name")
        attempt, owner, file = match.groups()
        require(OWNERS.get(owner) == int(attempt), f"incorrect attempt for {owner}")
        ident, size, digest = row["id"], row["size_in_bytes"], row["digest"]
        require(type(ident) is int and ident > 0 and ident not in seen_ids, "invalid or repeated artifact ID")
        require(type(size) is int and 0 < size < MAX_OUTER, f"invalid locked size for {owner}/{file}")
        require(digest.startswith("sha256:") and SHA.fullmatch(digest[7:]), f"invalid locked digest for {owner}/{file}")
        require(file not in groups[owner], f"duplicate named artifact for {owner}/{file}")
        groups[owner][file] = row
        seen_ids.add(ident)
    for owner, files in groups.items():
        require("receipt.json" in files and len(files) <= 500, f"incomplete lock group {owner}")
    return groups


def signed_location(value):
    try:
        url = urlsplit(value or "")
        host = url.hostname or ""
        return bool(
            url.scheme == "https" and url.port in (None, 443) and not url.username
            and url.password is None and url.path and not url.fragment
            and (host.endswith(".blob.core.windows.net") or host.endswith(".actions.githubusercontent.com"))
        )
    except ValueError:
        return False


def open_archive(opener, ident, token):
    url = f"https://api.github.com/repos/{REPOSITORY}/actions/artifacts/{ident}/zip"
    api = Request(url, headers={
        "Authorization": f"Bearer {token}",
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
    })
    try:
        return opener.open(api, timeout=60)
    except HTTPError as error:
        if error.code not in REDIRECTS:
            raise
        location = error.headers.get("Location")
        error.close()
        require(signed_location(location), "rejected signed download destination")
        # A new request carries neither GitHub headers nor credentials.
        return opener.open(Request(location), timeout=60)


def copy_stream(src, dst, limit):
    digest = hashlib.sha256()
    size = 0
    while block := src.read(BLOCK):
        size += len(block)
        require(size <= limit, "download or member exceeds size limit")
        digest.update(block)
        dst.write(block)
    return size, digest.hexdigest()


def unwrap(outer, output, expected_digest):
    # Bound the central directory before ZipFile materializes its entries.
    with outer.open("rb") as raw:
        length = outer.stat().st_size
        raw.seek(max(0, length - 65557))
        tail = raw.read(65557)
    eocd = tail.rfind(b"PK\x05\x06")
    require(eocd >= 0 and len(tail) - eocd >= 22, "invalid outer ZIP directory")
    _, disk, directory_disk, disk_entries, total_entries, directory_size, directory_offset, comment = (
        struct.unpack_from("<4s4H2LH", tail, eocd)
    )
    require(
        disk == directory_disk == 0 and disk_entries == total_entries == 1
        and comment == len(tail) - eocd - 22 and 46 <= directory_size <= 65536
        and directory_offset + directory_size <= length - len(tail) + eocd,
        "unsafe outer ZIP directory"
    )
    with ZipFile(outer) as archive:
        entries = archive.infolist()
        require(len(entries) == 1, "outer ZIP must contain exactly one file")
        entry = entries[0]
        mode = stat.S_IFMT(entry.external_attr >> 16)
        require(
            entry.filename == entry.orig_filename == output.name and not entry.is_dir()
            and mode in (0, stat.S_IFREG) and not entry.flag_bits & 1
            and entry.compress_type in (ZIP_STORED, ZIP_DEFLATED),
            "unsafe outer ZIP member"
        )
        cap = MAX_RECEIPT if output.name == "receipt.json" else MAX_OUTER - 1
        require(
            0 < entry.file_size <= cap and 0 < entry.compress_size <= outer.stat().st_size
            and entry.file_size <= 200 * entry.compress_size, "unsafe outer ZIP expansion"
        )
        partial = output.with_suffix(output.suffix + ".part")
        try:
            with archive.open(entry) as source, partial.open("xb") as target:
                size, digest = copy_stream(source, target, entry.file_size)
            require(size == entry.file_size, "outer ZIP member size mismatch")
            require(expected_digest is None or digest == expected_digest, "inner volume digest mismatch")
            partial.rename(output)
        finally:
            partial.unlink(missing_ok=True)


def fetch(row, output, token, expected_digest=None):
    outer = output.with_suffix(output.suffix + ".download")
    opener = build_opener(ProxyHandler({}), NoRedirect())
    for retry in range(3):
        try:
            with open_archive(opener, row["id"], token) as response, outer.open("xb") as dest:
                size, digest = copy_stream(response, dest, row["size_in_bytes"])
            require(size == row["size_in_bytes"], "locked archive size mismatch")
            require(f"sha256:{digest}" == row["digest"], "locked archive digest mismatch")
            unwrap(outer, output, expected_digest)
            return
        except HTTPError as error:
            error.close()
            if retry == 2 or error.code not in RETRY_HTTP:
                raise SealError(f"HTTP {error.code}") from None
        except (URLError, TimeoutError, ConnectionError, http.client.HTTPException):
            if retry == 2:
                raise SealError("transient download retries exhausted") from None
        finally:
            outer.unlink(missing_ok=True)
        time.sleep(2 ** retry)


def fetch_group(incoming, owner, group, token, receipts_only):
    directory = incoming / f"proof-{owner}"
    directory.mkdir()
    receipt_path = directory / "receipt.json"
    try:
        fetch(group["receipt.json"], receipt_path, token)
        receipt = json.loads(receipt_path.read_bytes())
        expected_owner = owner if owner == "base" else int(owner[5:])
        require(receipt["owner"] == expected_owner, "receipt belongs to a different owner")
        volumes = receipt["volumes"]
        require(len(volumes) == len(group) - 1, "receipt and lock have different volume counts")
        for index, volume in enumerate(volumes):
            file = f"objects-{index:04}.zip"
            require(volume["name"] == file and file in group and SHA.fullmatch(volume["sha256"]),
                    "receipt volume inventory is invalid")
            if not receipts_only:
                fetch(group[file], directory / file, token, volume["sha256"])
    except SealError as error:
        raise SealError(f"{owner}: {error}") from None
    except (BadZipFile, zlib.error, RuntimeError, ValueError, KeyError, TypeError, AttributeError, OSError):
        raise SealError(f"{owner}: invalid archive, receipt, or local destination") from None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lock", type=Path, required=True)
    parser.add_argument("--incoming", type=Path, required=True)
    parser.add_argument("--receipts-only", action="store_true")
    args = parser.parse_args()
    try:
        token = os.environ.get("GH_TOKEN")
        require(token and token.strip() == token and "\r" not in token and "\n" not in token, "GH_TOKEN is required")
        groups = read_lock(args.lock)
        args.incoming.mkdir(mode=0o700, exist_ok=False)
        with ThreadPoolExecutor(max_workers=4) as pool:
            def download(item):
                owner, group = item
                fetch_group(args.incoming, owner, group, token, args.receipts_only)
            for result in pool.map(download, groups.items()):
                pass
        print(f"Verified {len(groups)} owner groups ({'receipts only' if args.receipts_only else 'all artifacts'}).")
        return 0
    except SealError as error:
        print(f"Seal fetch failed: {error}", file=sys.stderr)
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        print("Seal fetch failed: invalid lock or destination.", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
