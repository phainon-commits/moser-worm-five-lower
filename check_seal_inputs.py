"""Check the pinned proof inventory before restoring the objects for run 23."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import shutil

from fetch_seal import OWNERS, SHA, read_lock
from replay import VOLUME_BYTES, digest, insist, object_paths, owner_name, seal_input_manifest

MANIFEST = "1233c3e8ee147721e95672deb9289c87fac40f03eda382dc2a742620bc8aa4c2"
GIB = 1024**3


def validate_receipts(groups, incoming, manifest, *, require_volumes=True):
    doc = json.loads(manifest.read_bytes())
    insist(seal_input_manifest(doc, digest(manifest)) == MANIFEST, "unexpected input manifest")
    expected = defaultdict(set)
    for module in doc["modules"]:
        expected[owner_name(module["owner"])].add(module["name"])
    insist(set(expected) == set(OWNERS) | {"join"}, "missing manifest owner")
    insist(set(groups) == set(OWNERS), "incomplete lock")
    total = 0
    paths = set()
    for owner, group in groups.items():
        directory = incoming / ("proof-" + owner)
        receipt = json.loads((directory / "receipt.json").read_bytes())
        insist(receipt["manifest"] == MANIFEST and owner_name(receipt["owner"]) == owner,
               f"wrong receipt for {owner}")
        insist(set(receipt["modules"]) == expected[owner], f"wrong module set for {owner}")
        files = set()
        for name, record in receipt["modules"].items():
            allowed = object_paths(name)
            obj = record["files"]
            insist(record["kernel"] is True and allowed[0] in obj and set(obj) <= set(allowed)
                   and all(SHA.fullmatch(s) for s in obj.values()) and not paths.intersection(obj),
                   f"invalid object record for {name}")
            files.update(obj)
            paths.update(obj)
        volumes = receipt["volumes"]
        sequence = [f"objects-{i:04}.zip" for i in range(len(volumes))]
        insist([v["name"] for v in volumes] == sequence and set(group) == {"receipt.json", *sequence},
               f"inconsistent inventory for {owner}")
        if require_volumes:
            insist({p.name for p in directory.iterdir()} == set(group), f"missing local file for {owner}")
        for volume in volumes:
            members = volume["files"]
            raw = volume["raw_bytes"]
            insist(type(raw) is int and 0 < raw <= VOLUME_BYTES and SHA.fullmatch(volume["sha256"])
                   and members and len(members) == len(set(members)) and set(members) <= files,
                   f"invalid volume in {owner}")
            total += raw
            files.difference_update(members)
        insist(not files, f"missing objects in {owner}")
    return total


def check_budget(total, limit, free):
    insist(0 < total == limit <= 80 * GIB, f"receipt total {total} does not match approved budget {limit}")
    insist(free >= total + 12 * GIB, "insufficient disk for objects, dependencies and final checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--incoming", required=True, type=Path)
    parser.add_argument("--limit", required=True, type=int)
    args = parser.parse_args()
    groups = read_lock(Path("seal-inputs.json"))
    size = validate_receipts(groups, args.incoming, Path("build-manifest.json"))
    free = shutil.disk_usage(args.incoming).free
    print(f"Verified {len(groups)} receipts. Expanded bytes {size}, available bytes {free}.", flush=True)
    check_budget(size, args.limit, free)
