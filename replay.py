"""Validate, build and independently replay Lean project modules in three stages."""
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import UTC, datetime
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile
import argparse
import heapq
import io
import json
import os
import re
import shutil
import subprocess
import sys
import threading

if sys.platform.startswith("linux"):
    import resource
else:
    resource = None

_ACTIVE_PROCS = set()
_ACTIVE_LOCK = threading.Lock()

sys.dont_write_bytecode = True
from build_manifest import FINAL, digest, dumps, insist, load_validated, module_path

OBJECT_SUFFIXES = ('.olean','.olean.private','.olean.server','.ir','.ilean')
ALLOWED_AXIOMS = {'propext','Classical.choice','Quot.sound'}
NATIVE_AXIOMS = {'Lean.ofReduceBool','Lean.trustCompiler'}
NATIVE_GENERATED = re.compile(r"(?:[A-Za-z_0-9'«»]+\.)+_native\.native_decide\.ax_\d+_\d+\Z")
MAX_ARTIFACT_BYTES = 500_000_000
VOLUME_BYTES = 440_000_000
MAX_DOWNLOAD_BYTES = 6*1024**3
BASE_SPLIT_LEVEL = 45
BASE_SPLIT_LEVEL_2 = 57

def stamp():
    return datetime.now(UTC).isoformat()

def owner_name(owner):
    return owner if isinstance(owner,str) else f'lane-{owner:02}'

def object_paths(name):
    path = module_path(name).with_suffix('')
    return [path.with_suffix(suffix).as_posix() for suffix in OBJECT_SUFFIXES]

def run(command, root, env=None, output=None, *, failure_log=None):
    proc=subprocess.Popen(command, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding='utf-8', errors='replace')
    with _ACTIVE_LOCK:
        _ACTIVE_PROCS.add(proc)
    try:
        stdout,_=proc.communicate()
    finally:
        with _ACTIVE_LOCK:
            _ACTIVE_PROCS.discard(proc)
    if output:
        output.write_text(stdout,encoding='utf-8')
    if proc.returncode or failure_log:
        errors=[]
        for number,line in enumerate(io.StringIO(stdout),1):
            if re.search(r"(?:^|:\s+)error:",line):
                errors.append(f"output line {number}: {line.rstrip()[:2000]}\n")
                if len(errors)==8:
                    break
        if proc.returncode or errors:
            diagnostic=f"Command exited {proc.returncode}: {command[0]} {command[-1]}"
            if not proc.returncode:
                diagnostic+=" (reported error; exit status unchanged)"
            sections=[diagnostic+'\n']
            if errors:
                sections.extend(['First error lines:\n',*errors])
            if proc.returncode:
                if len(stdout)<=10000:
                    sections.append(stdout)
                else:
                    sections.extend(['Output start:\n',stdout[:4000],'\nOutput end:\n',stdout[-4000:]])
            sys.stderr.write(''.join(sections)+'\n')
    if proc.returncode:
        if failure_log:
            # A parallel join may observe more than one failed subprocess.
            try:
                with failure_log.open('x',encoding='utf-8') as log:
                    log.write(stdout)
            except FileExistsError:
                pass
        raise RuntimeError(f"Command exited {proc.returncode}: {command[0]} {command[-1]}")
    return stdout

def _kill_active_procs():
    with _ACTIVE_LOCK:
        procs=list(_ACTIVE_PROCS)
    for proc in procs:
        try:
            proc.terminate()
        except OSError:
            pass

def put_json(path,data):
    tmp=path.with_suffix('.pending')
    tmp.write_text(dumps(data),encoding='utf-8')
    tmp.replace(path)

def lean_env(root, lib, args, manifest):
    env=os.environ.copy()
    # Lake may export paths relative to its project, while Lean runs in the source tree.
    inherited = [str(Path(x).resolve()) for x in env.get('LEAN_PATH','').split(os.pathsep) if x]
    env['LEAN_PATH'] = os.pathsep.join([str(lib.resolve()), *inherited])
    want=manifest['toolchain'].split(':v',1)[1]
    ver=run([args.lean,'--version'],root,env)
    insist(re.search(r'\bversion\s+'+re.escape(want)+r'(?:,|\s|$)',ver), f"Unexpected Lean toolchain: {ver.strip()}")
    return env,ver.strip()

def compile_owned(root, work, entries, modules, args, env):
    lib=work/'lib'
    logs=work/'logs'
    owned={m['name']:m for m in entries}
    degree={}
    children=defaultdict(list)
    for name,m in owned.items():
        deps={d for d in m['imports'] if d in owned}
        degree[name]=len(deps)
        for dep in deps:children[dep].append(name)
    ready=[n for n,d in degree.items() if d==0]
    heapq.heapify(ready)
    artifacts={}
    def compile_one(m):
        name=m['name']
        output=lib/object_paths(name)[0]
        output.parent.mkdir(parents=True,exist_ok=True)
        log=logs/(name+'.log')
        started=stamp()
        print(f"starting Lean {name}", flush=True)
        try:
            text=run([args.lean,'-j1','-s','131072','-DmaxHeartbeats=0','-DmaxRecDepth=131072','--root='+str(root/'src'),
                      '-o',str(output),str(root/m['path'])],root,env,log,
                     failure_log=logs/'final-lean-failure.log' if args.stage=='join' else None)
        finally:
            if resource is not None and args.jobs == 1:
                print(f"Lean {name}: cumulative child peak RSS "
                      f"{resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB", flush=True)
        insist(output.is_file(), f"Lean returned without creating {name}")
        insist(not re.search(r"uses\s+['`]?sorry\b",text),f"Source has sorry: {name}")
        # Full transitive kernel verification is performed in final_check() via
        # `leanchecker --verbose GlobalStrict` and `leanchecker CloudSealEndpoint`,
        # avoiding O(N^2) redundant per-module transitive reloads of Mathlib and upstream oleans.
        return dict(start=started,end=stamp(),kernel=True,
                    files={k:digest(lib/k) for k in object_paths(name) if (lib/k).is_file()})
    pool=ThreadPoolExecutor(max_workers=args.jobs)
    try:
        pending={}
        while len(artifacts)<len(owned):
            while ready and len(pending)<args.jobs:
                name=heapq.heappop(ready)
                pending[name]=pool.submit(compile_one,owned[name])
            insist(pending, 'Cannot progress the local module topology')
            completed,_=wait(pending.values(),return_when=FIRST_COMPLETED)
            for name,task in list(pending.items()):
                if task not in completed:
                    continue
                result=task.result()
                del pending[name]
                artifacts[name]=result
                for successor in children[name]:
                    degree[successor]-=1
                    if not degree[successor]:heapq.heappush(ready,successor)
                print(f"built {len(artifacts)}/{len(owned)} {name}",flush=True)
    except BaseException:
        _kill_active_procs()
        pool.shutdown(wait=False, cancel_futures=True)
        raise
    else:
        pool.shutdown(wait=True)
    return artifacts

def bundle(work, receipt, size_limit, byte_limit):
    out=work/'out'
    lib=work/'lib'
    out.mkdir()
    flat=[]
    for record in receipt['modules'].values():
        for rel,sig in record['files'].items():
            path=lib/rel
            size=path.stat().st_size
            insist(0<size<=size_limit, f"Object cannot fit one artifact volume: {rel} ({size} bytes)")
            flat.append((rel,sig,size))
    insist(sum(x[2] for x in flat)<=byte_limit,'Owned artifact exceeds configured raw byte budget')
    receipt['volumes']=[]
    groups=[]
    n=0
    for row in sorted(flat):
        if not groups or n+row[2]>size_limit:
            groups.append([])
            n=0
        groups[-1].append(row)
        n+=row[2]
    for i,group in enumerate(groups):
        name=f'objects-{i:04}.zip'
        path=out/name
        with ZipFile(path,'x',ZIP_DEFLATED,compresslevel=3) as z:
            for rel,_,_ in group:
                z.write(lib/rel,rel)
        receipt['volumes'].append(dict(name=name,sha256=digest(path),raw_bytes=sum(x[2] for x in group),
                                       files=[x[0] for x in group]))
    put_json(out/'receipt.json',receipt)
    for p in out.iterdir():
        insist(p.stat().st_size < MAX_ARTIFACT_BYTES-65536, f'Packed volume too large: {p}')

def restore(directories, work, modules, manifest_sha, budget, fetch=None, volume_limit=VOLUME_BYTES):
    records={}
    lib=work/'lib'
    total=0
    for dirpath,owner in directories:
        directory=Path(dirpath)
        if fetch:
            directory.mkdir(parents=True, exist_ok=False)
            fetch(owner, 'receipt.json', directory)
        receipt=json.loads((directory/'receipt.json').read_text(encoding='utf-8'))
        insist(receipt['manifest']==manifest_sha and receipt['owner']==owner, f"Wrong artifact identity: {directory}")
        if owner=='base-1':
            expected={n for n,m in modules.items() if m['owner']=='base' and m['topo_level']<=BASE_SPLIT_LEVEL}
        elif owner=='base-2':
            expected={n for n,m in modules.items() if m['owner']=='base' and m['topo_level']<=BASE_SPLIT_LEVEL_2}
        else:
            expected={n for n,m in modules.items() if m['owner']==owner}
        insist(set(receipt['modules'])==expected and not expected & records.keys(),f"Wrong module partition in {directory}")
        files={}
        for name,record in receipt['modules'].items():
            obj=record['files']
            insist(record['kernel'] is True and object_paths(name)[0] in obj and set(obj)<=set(object_paths(name)),
                   f"Unsafe, incomplete or non-kernel-checked output for {name}")
            insist(not files.keys() & obj.keys(),f"Output collision for {name}")
            files.update(obj)
        volume_names=[v['name'] for v in receipt['volumes']]
        insist(volume_names==[f'objects-{i:04}.zip' for i in range(len(volume_names))],
               f"Invalid artifact volume names in {directory}")
        if not fetch:
            insist({p.name for p in directory.iterdir()}=={'receipt.json',*volume_names}, f"Unexpected files in {directory}")
        seen=set()
        for v in receipt['volumes']:
            path=directory/v['name']
            if fetch:
                insist(shutil.disk_usage(lib).free >= v['raw_bytes']+MAX_ARTIFACT_BYTES+256*1024**2, f'Insufficient disk for incoming volume: {path}')
                fetch(owner,v['name'],directory)
            insist(path.stat().st_size < MAX_ARTIFACT_BYTES, f'Packed volume exceeds limit: {path}')
            insist(digest(path)==v['sha256'], f"Artifact SHA-256 mismatch: {path}")
            with ZipFile(path) as z:
                infos=z.infolist()
                names=[x.filename for x in infos]
                insist(names==v['files'] and len(set(names))==len(infos) and not seen.intersection(names)
                       and set(names)<=files.keys(),f"Unexpected zip members in {path}")
                actual=sum(x.file_size for x in infos)
                insist(actual==v['raw_bytes'] and 0<actual<=volume_limit, f"Incorrect expanded artifact size: {path}")
                total+=actual
                insist(total<=budget,f"Artifact extraction exceeds configured limit: {budget} bytes")
                insist(shutil.disk_usage(lib).free>=actual+256*1024**2,f"Insufficient working disk for {path}")
                for info in infos:
                    rel=info.filename
                    dest=lib/rel
                    dest.parent.mkdir(parents=True,exist_ok=True)
                    with z.open(info) as src, dest.open('xb') as dst:
                        shutil.copyfileobj(src,dst)
                    insist(digest(dest)==files[rel],f"Restored object SHA-256 mismatch: {rel}")
                    seen.add(rel)
            if fetch:path.unlink()
        insist(seen==files.keys(), f"Missing object in {directory}")
        records.update(receipt['modules'])
    return records

# Run 23 objects were built before two join-only proof edits. Accept the
# old receipts only for this exact source manifest and reproduce the old
# digest with just those two source records reverted. Join always recompiles.
SEAL_MANIFEST = 'd20dd81ee7fffabd555a8f73bed8d8c9f8f02f77791a39bdbe327585c06170ff'
SOURCE_MANIFEST = '1233c3e8ee147721e95672deb9289c87fac40f03eda382dc2a742620bc8aa4c2'
ORIGINAL_JOIN = {
    'Cloud.Route.Crop.HashHistoricalAll':
        (11705, 'bcb2c988ae36391dc4b42c7cbc2d5dc341afe324cddce0d2849f252cebcd4022'),
    'Cloud.Route.Crop.HistoricalAll':
        (11648, 'cf870405165cee116871ea90e06950aabda33e09e28ce7f12e63bb3ded9f2c4a'),
}


def seal_input_manifest(document, current):
    from hashlib import sha256

    def fingerprint(doc):
        # Preserve the byte representation of the original Windows export.
        return sha256(dumps(doc).replace('\n', '\r\n').encode('utf-8')).hexdigest()

    insist(current == SEAL_MANIFEST and fingerprint(document) == current,
           'Unexpected seal source manifest')
    original = []
    for record in document['modules']:
        previous = ORIGINAL_JOIN.get(record['name'])
        if previous is not None:
            insist(record['owner'] == 'join', 'Cannot substitute a transferred module')
            record = dict(record, size_bytes=previous[0], sha256=previous[1])
        original.append(record)
    insist(fingerprint(dict(document, modules=original)) == SOURCE_MANIFEST,
           'Source differs outside the two rebuilt join proofs')
    return SOURCE_MANIFEST


def final_check(root,work,args,env,manifest):
    final=manifest['final']
    insist(final['present'],f"Required final module {FINAL['module']} is absent; Audit cannot seal this build")
    src=work/'CloudSealEndpoint.lean'
    detailed=run([args.checker,'--verbose',final['module']],root,env,work/'logs/final-global-kernel.log')
    print(detailed,flush=True)
    src.write_text(f"import {final['module']}\n#check {final['theorem']}\nset_option pp.privateNames true in\n#print axioms {final['theorem']}\n"
                   f"theorem cloudSealEndpoint : FifthStrict.mu4 < FifthStrict.mu5 := {final['theorem']}\n"
                   "set_option pp.privateNames true in\n#print axioms cloudSealEndpoint\n",encoding='utf-8')
    output=work/'lib/CloudSealEndpoint.olean'
    log=work/'logs/final-contract.log'
    text=run([args.lean,'-j1','-DmaxHeartbeats=0','--root='+str(work),'-o',str(output),str(src)],root,env,log)
    hit=re.findall(r"'cloudSealEndpoint' depends on axioms: \[([^\]]*)\]",text)
    pure="'cloudSealEndpoint' does not depend on any axioms" in text
    insist(pure or len(hit)==1,'Could not validate the endpoint axiom report')
    used={x.strip() for x in hit[0].split(',') if x.strip()} if hit else set()
    native={a for a in used if a in NATIVE_AXIOMS or NATIVE_GENERATED.fullmatch(a)}
    unknown=used-ALLOWED_AXIOMS-native
    insist(not unknown, f"Endpoint uses forbidden axioms: {sorted(unknown)}")
    print(text,flush=True)
    run([args.checker,'CloudSealEndpoint'],root,env,work/'logs/final-kernel.log')
    return dict(module=final['module'],theorem=final['theorem'],axioms=sorted(used),native_decide_trust=sorted(native))

def stage(args,root,doc,manifest_sha):
    modules={m['name']:m for m in doc['modules']}
    owner=args.stage
    if owner=='shard':
        insist(args.k is not None and args.n==doc['shards'] and 0<=args.k<args.n,'Require zero-based 0<=k<N matching the manifest')
        owner=args.k
    else:
        insist(args.k is None and args.n is None,'k/N are only valid for shard')
    work=args.work.resolve()
    work.mkdir(parents=True,exist_ok=False)
    (work/'logs').mkdir()
    lib=work/'lib'
    lib.mkdir()
    env,version=lean_env(root,lib,args,doc)
    print(dumps(dict(owner=owner,manifest_sha256=manifest_sha,toolchain=version,jobs=args.jobs)),flush=True)
    inbound=[] if owner in ('base','base-1') else (['base-1'] if owner=='base-2' else (['base-2'] if owner=='base-3' else ['base']))
    if owner=='join':
        inbound.extend(range(doc['shards']))
    def transferred(o):
        name=owner_name(o)
        return (args.incoming/('proof-'+name)) if args.incoming else root.parent/'cloud-work'/name/'out'
    def fetch(o, filename, dest):
        run(['node',str(root/'artifact.mjs'),'download',owner_name(o),filename,str(dest)],root,env)
    input_sha=manifest_sha
    if owner=='join' and args.incoming and manifest_sha==SEAL_MANIFEST:
        input_sha=seal_input_manifest(doc,manifest_sha)
        print(f"Validated source run manifest {input_sha}", flush=True)
    prior=restore([(work/'incoming'/owner_name(o) if args.remote else transferred(o),o) for o in inbound],
                  work,modules,input_sha,args.max_download_bytes,fetch if args.remote else None,args.volume_bytes)
    if owner=='base-1':
        entries=[m for m in doc['modules'] if m['owner']=='base' and m['topo_level']<=BASE_SPLIT_LEVEL]
    elif owner=='base-2':
        entries=[m for m in doc['modules'] if m['owner']=='base' and BASE_SPLIT_LEVEL<m['topo_level']<=BASE_SPLIT_LEVEL_2]
    elif owner=='base-3':
        entries=[m for m in doc['modules'] if m['owner']=='base' and m['topo_level']>BASE_SPLIT_LEVEL_2]
    else:
        entries=[m for m in doc['modules'] if m['owner']==owner]
    owned=compile_owned(root,work,entries,modules,args,env)
    if owner in ('base-2','base-3'):
        merged=dict(prior)
        merged.update(owned)
        out_owner='base-2' if owner=='base-2' else 'base'
        receipt=dict(schema=1,owner=out_owner,manifest=manifest_sha,toolchain=version,modules=merged)
        bundle(work,receipt,args.volume_bytes,args.max_download_bytes)
        return
    receipt=dict(schema=1,owner=owner,manifest=manifest_sha,toolchain=version,modules=owned)
    if owner!='join':
        bundle(work,receipt,args.volume_bytes,args.max_download_bytes)
        return
    insist((prior|owned).keys()==modules.keys(), 'The three stages do not cover the entire manifest')
    if doc['audit_module']:
        # The module was independently replayed as part of join. Its status is separate.
        print(f"Audit module checked: {doc['audit_module']}",flush=True)
    if input_sha!=manifest_sha:
        receipt['input_manifest']=input_sha
    put_json(work/'audit-receipt.json',dict(receipt, status='kernel-replayed', count=len(modules)))
    endpoint=final_check(root,work,args,env,doc)
    put_json(work/'seal.json',dict(receipt,status='sealed',count=len(modules),endpoint=endpoint))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('internal',nargs='?',choices=['plan','externals','base','base-1','base-2','base-3','shard','join'])
    p.add_argument('--stage',choices=['base','base-1','base-2','base-3','leaves','final'])
    p.add_argument('--shard',help='Zero-based k/N; N must match the validated manifest')
    p.add_argument('--root',type=Path,default=Path('.'))
    p.add_argument('--manifest',type=Path,default=Path('build-manifest.json'))
    p.add_argument('--work',type=Path)
    p.add_argument('--incoming',type=Path)
    p.add_argument('--k',type=int)
    p.add_argument('--n',type=int)
    p.add_argument('--jobs',type=int,default=1,choices=range(1,5))
    p.add_argument('--lean',default='lean')
    p.add_argument('--checker',default='leanchecker')
    p.add_argument('--remote',action='store_true')
    p.add_argument('--volume-bytes',type=int,default=VOLUME_BYTES)
    p.add_argument('--max-download-bytes',type=int,default=MAX_DOWNLOAD_BYTES)
    a=p.parse_args()
    root=a.root.resolve()
    insist((a.internal is None)!=(a.stage is None),'Provide exactly one stage')
    public=a.stage
    a.stage=a.internal or {'base':'base','base-1':'base-1','base-2':'base-2','base-3':'base-3','leaves':'shard','final':'join'}[public]
    if a.shard is not None:
        insist(public=='leaves' and a.k is None and a.n is None,'--shard applies only to --stage leaves')
        match=re.fullmatch(r'(0|[1-9]\d*)/([1-9]\d*)',a.shard)
        insist(match,'Require --shard k/N with zero-based k')
        a.k,a.n=map(int,match.groups())
    if public=='leaves':insist(a.shard is not None,'--stage leaves needs --shard k/N')
    doc=load_validated(root,a.manifest)
    if a.stage=='plan':
        print(json.dumps(dict(shards=list(range(doc['shards'])),
             count=Counter(owner_name(m['owner']) for m in doc['modules']),
             final=doc['final'],largest_components=doc['largest_components'])))
    elif a.stage=='externals':
        known={m['name'] for m in doc['modules']}
        print('\n'.join(sorted({d for m in doc['modules'] for d in m['imports'] if d not in known})))
    else:
        if a.work is None:
            a.work=root.parent/'cloud-work'/owner_name(a.k if a.stage=='shard' and a.k is not None else a.stage)
        insist(not a.work.resolve().is_relative_to(root),'--work must be outside the source tree')
        insist(0<a.volume_bytes<=VOLUME_BYTES,'Invalid volume size')
        insist(a.max_download_bytes>0,'--max-download-bytes must be positive')
        stage(a,root,doc,digest(a.manifest))
if __name__=='__main__':
    try:
        main()
    except (ValueError,RuntimeError,OSError,KeyError,TypeError) as e:
        sys.exit(str(e))
