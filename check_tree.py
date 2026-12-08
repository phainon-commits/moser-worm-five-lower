"""Check the exact source-only public tree and the Git single-file policy."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re
import sys
import tomllib
sys.dont_write_bytecode = True
from build_manifest import load_validated, scan

FORBIDDEN = re.compile(rb"(?<![A-Za-z0-9_'])"
                       rb"(sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern|csimp)"
                       rb"(?![A-Za-z0-9_'])")
LOCAL_ARTIFACTS = {'.olean', '.ilean', '.ir', '.pyc', '.dll', '.exe', '.log', '.o'}
MAX_LEAN_BYTES = 50_000_000

def verify(root, manifest_path=None):
    manifest_path=manifest_path or root / "build-manifest.json"
    def policy(rel,data):
        hit=FORBIDDEN.search(data)
        if hit or len(data)>=MAX_LEAN_BYTES:
            raise ValueError(f'Lean source policy failed for src/{rel}: {hit[0] if hit else len(data)}')
    source=scan(root,check_source=policy)
    manifest = load_validated(root,manifest_path,scanned=source)
    expected = {m['path'] for m in manifest['modules']}
    if not (1 <= manifest['shards'] <= 64):
        raise ValueError('Expected 1..64 lanes')
    lake = tomllib.loads((root/'lakefile.toml').read_text(encoding='utf-8'))
    mathlib = [dep for dep in lake['require'] if dep['name']=='mathlib']
    if len(mathlib)!=1 or mathlib[0]['rev']!=manifest['mathlib_commit']:
        raise ValueError('Lake mathlib pin and source manifest disagree')
    attrs = (root/'.gitattributes').read_text(encoding='utf-8').splitlines()
    if not attrs or attrs[-1].split() != ['*','-text']:
        raise ValueError('Git checkout byte-preservation rule is missing')
    edges=0
    stage_bytes=Counter()
    stage_counts=Counter()
    rows={m['name']:m for m in manifest['modules']}
    for n,m in rows.items():
        owner=m['owner']
        stage_bytes[str(owner)]+=m['size_bytes']
        stage_counts[str(owner)]+=1
        for imp in m['imports']:
            if imp not in rows:
                continue
            upstream=rows[imp]
            edges+=1
            if upstream['topo_level']>=m['topo_level']:
                raise ValueError(f'Non-increasing edge: {imp} to {n}')
            if owner!='join' and upstream['owner'] not in ('base',owner):
                raise ValueError(f'Cross-lane or retrograde edge: {imp} to {n}')

    paths = []
    for path in root.rglob('*'):
        rel = path.relative_to(root)
        if '.git' in rel.parts:
            continue
        if path.is_symlink():
            raise ValueError(f'Unexpected symlink: {rel}')
        if {'.lake','__pycache__'}.intersection(rel.parts) or path.suffix in LOCAL_ARTIFACTS or '.olean.' in path.name:
            raise ValueError(f'Local build product in public tree: {rel}')
        if not path.is_file():
            continue
        if path.suffix == '.lean':
            paths.append((rel.as_posix(),path.stat().st_size))
        if path.stat().st_size >= 100_000_000:
            raise ValueError(f'Oversized repository file: {rel}')
    if expected != {p for p,_ in paths}:
        raise ValueError('Manifest and repository Lean source sets differ')
    name, size = max(paths,key=lambda item:item[1])
    return {'lean_files':len(paths),'total_lean_bytes':sum(n for _,n in paths),
            'largest_source':name,'largest_bytes':size,'forbidden_tokens':0, 'internal_edges':edges, 'stage_counts':dict(stage_counts),
            'stage_source_bytes':dict(stage_bytes),'final':manifest['final'],
            'data_files':len(manifest['data']),
            'manifest_sha256':sha256(manifest_path.read_bytes()).hexdigest()}

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=Path(__file__).resolve().parent)
    parser.add_argument('--manifest',type=Path)
    args=parser.parse_args()
    print(json.dumps(verify(args.root.resolve(),args.manifest),indent=2))
