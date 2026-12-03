"""Plan a three-stage Lean replay without compiling a project module twice."""
from collections import defaultdict
from hashlib import file_digest, sha256
from pathlib import Path
import argparse
import heapq
import json
import re

NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*\Z")
EXT = frozenset("Lean Init Std Lake Mathlib Aesop Batteries Qq Plausible LeanSearchClient ProofWidgets ImportGraph Cli Mathport LeanChecker".split())
FINAL = {"module": "GlobalStrict", "theorem": "FifthStrict.GlobalStrict.fifth_worm_strict"}
IMPORT = re.compile(r"(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(\S+)\s*\Z")

def insist(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    with path.open('rb') as f:
        return file_digest(f, 'sha256').hexdigest()

def dumps(data):
    return json.dumps(data, ensure_ascii=False, sort_keys=True, indent=2) + '\n'

def module_path(name):
    insist(NAME.fullmatch(name), f"Invalid module {name!r}")
    return Path(*name.split('.')).with_suffix('.lean')

def imports(path, body=None):
    # Scan the header before the first declaration. Lean uses nested block comments.
    depth = 0
    result = []
    if body is None:body=path.read_text(encoding='utf-8-sig')
    for line in body.splitlines():
        code = []
        i = 0
        while i < len(line):
            token = line[i:i+2]
            if token == '/-':
                depth += 1
                code.append(' ')
                i += 2
            elif token == '-/' and depth:
                depth -= 1
                code.append(' ')
                i += 2
            elif token == '--' and not depth:
                break
            else:
                if not depth:
                    code.append(line[i])
                i += 1
        header = ''.join(code).strip()
        if not header or header in {'prelude', 'module'}:
            continue
        m = IMPORT.fullmatch(header)
        if m is None:
            insist(not re.search(r'\bimport\b', header.split(' ', 1)[0]), f"Cannot read import header in {path}: {header}")
            break
        name = m[1]
        module_path(name)
        result.append(name)
    return list(dict.fromkeys(result))

POLICY = re.compile(r'/-|-/|--|"|\b(?:include_str|sorryAx|sorry|admit|axiom)\b')
STR = re.compile(r'"(?:[^"\\]|\\.)*"')
DATA_NAME = re.compile(r"[A-Za-z0-9._/-]+\Z")

def data_inventory(root):
    folder = root/'data'
    if not folder.exists():
        return []
    insist(folder.is_dir() and not folder.is_symlink(), f"Invalid data directory: {folder}")
    result = []
    for p in sorted(folder.rglob('*')):
        insist(not p.is_symlink() and p.resolve().is_relative_to(folder.resolve()), f"Unsafe data path: {p}")
        if p.is_dir():
            continue
        rel = p.relative_to(root).as_posix()
        insist(p.is_file() and DATA_NAME.fullmatch(rel), f"Unsafe or non-ordinary data file {rel}")
        result.append(dict(path=rel,sha256=digest(p),size_bytes=p.stat().st_size))
    return result

def source_policy(root, path, body=None):
    if body is None:body=path.read_text(encoding='utf-8-sig')
    seen=set()
    pos=depth=0
    while hit:=POLICY.search(body,pos):
        code=hit[0]
        pos=hit.end()
        if code=='/-':
            depth+=1
        elif code=='-/' and depth:
            depth-=1
        elif depth:
            continue
        elif code=='--':
            end=body.find('\n',pos)
            pos=len(body) if end<0 else end+1
        elif code=='"':
            token=STR.match(body,hit.start())
            insist(token is not None, f"Unterminated string near byte {pos}: {path}")
            pos=token.end()
        elif code=='include_str':
            skip=re.match(r'\s*',body[pos:])
            arg=STR.match(body,pos+skip.end())
            insist(arg is not None,f"Expected an ordinary include_str string: {path}")
            rel=arg[0][1:-1]
            insist(DATA_NAME.fullmatch(rel) and not rel.startswith('/'),f"Nonportable include_str path {rel!r}: {path}")
            data=(path.parent/rel).resolve()
            insist(data.is_relative_to((root/'data').resolve()) and data.is_file(),
                   f"Missing include_str file or path escapes data/: {rel!r} in {path}")
            seen.add(data.relative_to(root).as_posix())
            pos=arg.end()
        elif code=='axiom':
            declaration=body[pos:body.find(':',pos)]
            insist('._native.native_decide.' not in declaration, f'Reserved native_decide axiom namespace: {path}')
        elif code in {'sorryAx','sorry','admit'}:
            raise ValueError(f"Forbidden Lean token {code!r}: {path}")
    insist(depth==0, f"Unterminated block comment: {path}")
    return sorted(seen)

def scan(root, *, check_source=None):
    src = root/'src'
    insist(src.is_dir() and not src.is_symlink(), 'Missing ordinary src directory')
    modules = {}
    for p in sorted(src.rglob('*.lean')):
        insist(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(src.resolve()),
               f"Non-ordinary Lean source: {p}")
        rel = p.relative_to(src)
        name = '.'.join(rel.with_suffix('').parts)
        insist(rel == module_path(name) and name.split('.')[0] not in EXT, f"Local module shadows dependency or has invalid name: {rel}")
        insist(name not in modules, f"Duplicate module: {name}")
        raw=p.read_bytes()
        if check_source is not None:check_source(rel,raw)
        body=raw.decode('utf-8-sig')
        modules[name] = {'name': name, 'path': 'src/'+rel.as_posix(),
                         'sha256': sha256(raw).hexdigest(), 'imports': imports(p,body),
                         'size_bytes': len(raw), 'includes': source_policy(root,p,body)}
    return modules

def graph(modules):
    deps = {}
    children = defaultdict(list)
    for name,m in modules.items():
        deps[name] = set()
        for dep in m['imports']:
            if dep in modules:
                deps[name].add(dep)
                children[dep].append(name)
            else:
                insist(dep.split('.')[0] in EXT, f"Missing local module {dep}: imported by {name}")
    degree = {n:len(d) for n,d in deps.items()}
    queue = [n for n,d in degree.items() if d==0]
    heapq.heapify(queue)
    order = []
    while queue:
        n = heapq.heappop(queue)
        order.append(n)
        for m in children[n]:
            degree[m] -= 1
            if not degree[m]:
                heapq.heappush(queue, m)
    insist(len(order)==len(deps), 'Import cycle: '+', '.join(n for n,d in degree.items() if d)[:1000])
    return order,deps,children

def levels(order,deps):
    result={}
    for name in order:
        result[name]=max((result[d]+1 for d in deps[name]),default=0)
    return result

def closure(names, edges):
    seen = set(names)
    queue = list(names)
    while queue:
        for dep in edges[queue.pop()]:
            if dep not in seen:
                seen.add(dep)
                queue.append(dep)
    return seen

def owners(modules, order, deps, children, base_named, join_named, shards, weight):
    base = closure(base_named, deps)
    join = closure(join_named, children)
    insist(not base & join, f"Modules belong to both base and join: {sorted(base&join)[:10]}")
    owner = dict.fromkeys(base, 'base') | dict.fromkeys(join, 'join')
    remainder = set(modules)-base-join
    components = []
    for start in order:
        if start not in remainder:
            continue
        remainder.remove(start)
        todo = [start]
        group = [start]
        while todo:
            n = todo.pop()
            for m in (*deps[n],*children[n]):
                if m in remainder:
                    remainder.remove(m)
                    group.append(m)
                    todo.append(m)
        components.append((sum(weight[n] for n in group),min(group),group))
    bins = [(0,i) for i in range(shards)]
    for count,_,group in sorted(components, key=lambda g:(-g[0],g[1])):
        size,k = heapq.heappop(bins)
        owner.update(dict.fromkeys(group,k))
        heapq.heappush(bins,(size+count,k))
    return owner, [len(c[2]) for c in sorted(components, reverse=True)[:10]]

def build(root, shards, base, join, audit, *, scanned=None, module_overhead=0):
    root=root.resolve()
    insist(1<=shards<=20, 'shards must be in [1,20]')
    toolchain = (root/'lean-toolchain').read_text(encoding='utf-8-sig').strip()
    pin = (root/'mathlib-rev').read_text(encoding='utf-8-sig').strip()
    insist(re.fullmatch(r'leanprover/lean4:v\d+\.\d+\.\d+(?:-rc\d+)?', toolchain), 'Expected an exact Lean version')
    insist(re.fullmatch(r'[0-9a-f]{40}', pin), 'Expected a full mathlib commit')
    modules = scan(root) if scanned is None else scanned
    insist(modules, 'src contains no modules')
    order,deps,children = graph(modules)
    final = FINAL | {'present': FINAL['module'] in modules}
    if final['present']:
        join = [*join,final['module']]
    if audit:
        module_path(audit)
        join = [*join,audit]
    for n in (*base,*join):
        insist(n in modules, f"Unknown partition seed: {n}")
    insist(module_overhead>=0, 'Invalid per-module scheduling overhead')
    weight = {n:max(m['size_bytes'],1)+module_overhead for n,m in modules.items()}
    tier=levels(order,deps)
    inventory=data_inventory(root)
    insist({f for m in modules.values() for f in m['includes']} <= {f['path'] for f in inventory},'Unregistered include')
    assignment, components = owners(modules, order, deps, children, base, join, shards, weight)
    return dict(schema=1, toolchain=toolchain, mathlib_commit=pin, shards=shards,
                audit_module=audit, final=final, largest_components=components, data=inventory,
                modules=[modules[n] | {'owner':assignment[n],'topo_level':tier[n]} for n in order])

def load_validated(root, path, *, scanned=None):
    data = json.loads(path.read_text(encoding='utf-8-sig'))
    insist(data['schema']==1 and 1<=data['shards']<=20, 'Unknown manifest schema or invalid shard count')
    insist(data['toolchain']==(root/'lean-toolchain').read_text(encoding='utf-8-sig').strip(), 'Toolchain pin mismatch')
    insist(data['mathlib_commit']==(root/'mathlib-rev').read_text(encoding='utf-8-sig').strip(), 'Mathlib pin mismatch')
    modules = scan(root) if scanned is None else scanned
    order,deps,_ = graph(modules)
    insist([m['name'] for m in data['modules']]==order, 'Manifest is not the full canonical dependency order')
    owners = {}
    tier=levels(order,deps)
    inventory=data_inventory(root)
    insist(data['data']==inventory, 'Data paths, sizes or hashes differ from manifest')
    insist({f for m in modules.values() for f in m['includes']} <= {f['path'] for f in inventory},'Unregistered include')
    for m in data['modules']:
        name = m['name']
        own = m['owner']
        insist(type(own) is int and 0<=own<data['shards'] or own in ('base','join'), f"Invalid owner for {name}")
        insist({k:v for k,v in m.items() if k not in {'owner','topo_level'}}==modules[name], f"Source path, digest or imports mismatch for {name}")
        insist(m['topo_level']==tier[name],f'Incorrect topological depth for {name}')
        for d in deps[name]:
            allowed = [own] if own=='base' else ['base',own]
            insist(own=='join' or owners[d] in allowed, f"Illegal cross-stage edge {name} → {d}")
        owners[name] = own
    insist(data['final']==FINAL | {'present': FINAL['module'] in modules}, 'Final contract mismatch')
    if data['final']['present']:
        insist(owners[FINAL['module']]=='join', 'Final module must be owned by join')
    audit = data['audit_module']
    if audit:
        insist(audit in owners and owners[audit]=='join', 'Audit module must be owned by join')
    return data

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root',type=Path,default=Path('.'))
    p.add_argument('--out',type=Path,default=Path('build-manifest.json'))
    p.add_argument('--shards',type=int,default=20)
    p.add_argument('--base',action='append',default=[])
    p.add_argument('--join',action='append',default=[])
    p.add_argument('--audit')
    a = p.parse_args()
    result=build(a.root,a.shards,a.base,a.join,a.audit)
    if a.out.exists():
        if a.out.read_text(encoding='utf-8-sig') != dumps(result):
            p.error(f"Refusing to overwrite different manifest: {a.out}")
    else:
        a.out.write_text(dumps(result),encoding='utf-8')
    counts=defaultdict(int)
    for m in result['modules']:counts[str(m['owner'])]+=1
    print(json.dumps(dict(counts=counts,largest_components=result['largest_components'],final=result['final'])))
if __name__=='__main__':
    main()
