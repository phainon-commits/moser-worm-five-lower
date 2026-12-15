"""Representative tests using a real Lean toolchain and isolated fixture files."""
from pathlib import Path
from hashlib import sha256
from datetime import UTC, datetime
import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent

def run(args, expect, contains=None):
    p=subprocess.run([sys.executable,'-B',*map(str,args)],stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
    if (p.returncode==0) != expect or contains and contains not in p.stdout:
        raise RuntimeError(f"Unexpected test result ({p.returncode}): {args}\n{p.stdout}")
    return p.stdout

def seed(root,final):
    src=root/'src'
    src.mkdir(parents=True)
    for f in ('lean-toolchain','mathlib-rev'):
        shutil.copyfile(HERE/f,root/f)
    (root/'data').mkdir()
    (root/'data/example.txt').write_bytes(b'check exact bytes\n')
    sources={
        'Common': 'def one : Nat := 1\ndef payload : String := include_str "../data/example.txt"\n',
        'P': 'import Common\ntheorem p : one = 1 := rfl\n',
        'Q': 'import Common\ntheorem q : one = 1 := rfl\n',
        'Audit':'import P\nimport Q\ntheorem checked : one = 1 := p.trans q.symm\n',
    }
    if final is not None:
        sources['GlobalStrict']='''import Audit
namespace FifthStrict
def mu4 : Nat := 0
def mu5 : Nat := one
namespace GlobalStrict
'''+final+'\nend GlobalStrict\nend FifthStrict\n'
    for name,content in sources.items():
        (src/(name+'.lean')).write_text(content,encoding='utf-8')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--lean',default='lean')
    p.add_argument('--checker',default='leanchecker')
    p.add_argument('--case',choices=['success','native','private-native','conditional','absent-endpoint','missing-module','forbidden-axiom'])
    a=p.parse_args()
    area=Path(tempfile.mkdtemp(prefix='fixture-',dir=a.work))
    start=datetime.now(UTC).isoformat()
    outcomes={}
    for case,final,okay in [
        ('success','theorem fifth_worm_strict : mu4 < mu5 := by decide',True),
        ('native','theorem fifth_worm_strict : mu4 < mu5 := by native_decide',True),
        ('private-native','private theorem batchOK : mu4 < mu5 := by native_decide\n'
                          'theorem fifth_worm_strict : mu4 < mu5 := batchOK',True),
        ('conditional','theorem fifth_worm_strict (h : mu4 < mu5) : mu4 < mu5 := h',False),
        ('absent-endpoint','theorem fifth_worm_strict_of_route (h : mu4 < mu5) : mu4 < mu5 := h',False),
        ('missing-module',None,False),
        ('forbidden-axiom','axiom fifth_worm_strict : mu4 < mu5',False),
    ]:
        if a.case and a.case!=case:continue
        d=area/case
        src=d/'project'
        seed(src,final)
        doc=src/'build-manifest.json'
        run([HERE/'build_manifest.py','--root',src,'--out',doc,'--shards','2','--base','Common','--audit','Audit'],True)
        cmd=[HERE/'replay.py']
        common=['--root',src,'--manifest',doc,'--lean',a.lean,'--checker',a.checker]
        incoming=None if case=='success' else d/'incoming'
        if incoming:incoming.mkdir()
        def execute(stage,name,extra=(),expect=True,match=None):
            override=['--work',d/name,'--incoming',incoming] if incoming else []
            return run([*cmd,'--stage',stage,*common,*override,*extra],expect,match)
        if case=='success':
            q=src/'src/P.lean'
            old=q.read_bytes()
            q.write_bytes(old+b'\n')
            run([*cmd,'plan',*common],False,'digest or imports mismatch')
            q.write_bytes(old)
            payload=src/'data/example.txt'
            old=payload.read_bytes()
            payload.write_bytes(b'changed')
            run([*cmd,'plan',*common],False,'Data paths, sizes or hashes')
            payload.write_bytes(old)
        execute('base','base')
        if incoming:shutil.copytree(d/'base/out',incoming/'proof-base')
        if case=='success':
            execute('leaves','bad-index',['--shard','2/2'],False,'zero-based')
        for k in range(2):
            execute('leaves',f'lane{k}',['--shard',f'{k}/2','--jobs','2'])
            if incoming:shutil.copytree(d/f'lane{k}/out',incoming/f'proof-lane-{k:02}')
        if case=='success':
            volume=d/'cloud-work/lane-00/out/objects-0000.zip'
            old=volume.read_bytes()
            volume.write_bytes(old+b'bad')
            run([*cmd,'--stage','final',*common,'--work',d/'bad-archive'],False,'Artifact SHA-256 mismatch')
            volume.write_bytes(old)
        execute('final','join',expect=okay,match=None if okay else {
            'missing-module':'Required final module',
            'conditional':'Type mismatch',
            'absent-endpoint':'Unknown',
            'forbidden-axiom':'forbidden axioms',
        }[case])
        result=d/'join' if incoming else d/'cloud-work/join'
        assert (result/'audit-receipt.json').is_file()
        assert (result/'seal.json').is_file()==okay
        if case in ('native','private-native'):
            seal=json.loads((result/'seal.json').read_bytes())
            assert any('._native.native_decide.ax_' in a for a in seal['endpoint']['native_decide_trust'])
            if case=='private-native':
                assert any(a.startswith('_private.') for a in seal['endpoint']['native_decide_trust'])
        outcomes[case]=True
    receipt=area/'test-receipt.json'
    receipt.write_text(json.dumps(dict(start=start,end=datetime.now(UTC).isoformat(),
         outcomes=outcomes,negative=['altered source','altered include', 'wrong shard index','modified transfer'] if 'success' in outcomes else []),indent=2),encoding='utf-8')
    print(receipt)
if __name__=='__main__':
    main()
