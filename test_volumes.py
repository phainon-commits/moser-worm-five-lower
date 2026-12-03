"""Exercise volume restore with opaque objects without invoking Lean."""
import argparse
from pathlib import Path
import shutil
import tempfile
from datetime import UTC,datetime

from replay import bundle, restore, digest, dumps

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--work',type=Path,required=True)
    args=p.parse_args()
    started=datetime.now(UTC)
    root=Path(tempfile.mkdtemp(prefix='volumes-',dir=args.work))
    owner=root/'owner'
    lib=owner/'lib'
    lib.mkdir(parents=True)
    entries={}
    for i in range(6):
        f=lib/f'M{i}.olean'
        f.write_bytes(bytes(range(256))*2+bytes([i]))
        entries[f'M{i}']={'kernel':True,'files':{f.name:digest(f)}}
    bundle(owner,{'owner':'base','manifest':'fixture','modules':entries},1200,10000)
    expected={n:{'owner':'base'} for n in entries}
    files=list((owner/'out').glob('objects-*.zip'))
    assert len(files)==3
    for case in ('success','missing','wrong'):
        work=root/case
        (work/'lib').mkdir(parents=True)
        def fetch(group,name,dest):
            assert group=='base'
            assert not list(dest.glob('objects-*.zip'))
            if name=='objects-0001.zip':
                if case=='missing':raise FileNotFoundError(name)
                if case=='wrong':name='objects-0000.zip'
                target=dest/'objects-0001.zip'
            else:target=dest/name
            shutil.copyfile(owner/'out'/name,target)
        try:
            restore([(work/'in','base')],work,expected,'fixture',10000,fetch,1200)
        except (ValueError,FileNotFoundError) as e:
            assert case=='missing' and isinstance(e,FileNotFoundError) or case=='wrong' and 'SHA-256 mismatch' in str(e)
        else:
            assert case=='success'
            assert all(digest(work/'lib'/f.name)==digest(f) for f in lib.iterdir())
            assert not list((work/'in').glob('*.zip'))
    receipt=root/'receipt.json'
    receipt.write_text(dumps(dict(start=started.isoformat(),end=datetime.now(UTC).isoformat(),
        volumes=len(files),size_bytes=[p.stat().st_size for p in sorted(files)],
        verified=['streamed restore','missing volume refused','wrong volume rejected'])),encoding='utf-8')
    print(receipt,digest(receipt))
if __name__=='__main__':
    main()
