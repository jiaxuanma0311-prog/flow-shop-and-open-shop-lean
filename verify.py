"""Build and audit the archived shop scheduling formalization (Python 3.10+)."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sha = lambda p: sha256(p.read_bytes()).hexdigest()
def require(test, msg):
    if not test:
        raise RuntimeError(msg)

def inventory(name):
    result = {}
    for row in (ROOT/name).read_text('utf-8').splitlines():
        digest, key = row.split('  ', 1)
        p = ROOT / key
        require(p.is_file() and sha(p) == digest, 'Modified or missing: ' + key)
        result[p] = digest
    return result

def inputs():
    if (ROOT/'SHA256SUMS').exists():
        inventory('SHA256SUMS')
    hashes = inventory('sources.sha256')
    inventory('manuscript.sha256')
    require(set(hashes) == set((ROOT/'src').rglob('*.lean')), 'Source inventory mismatch')
    files = {}
    deps = {}
    for p in hashes:
        r = p.relative_to(ROOT/'src')
        if r.parts[0] == 'Proofs':
            r = r.relative_to('Proofs')
        n = '.'.join(r.with_suffix('').parts)
        require(n not in files and re.fullmatch(r'[A-Za-z][\w.]*', n), 'Ambiguous module '+n)
        files[n] = p
        deps[n] = {d for line in re.findall(r'^\s*import[ \t]+([^\n]+)', p.read_text('utf-8-sig'),re.M)
                   for d in line.split('--')[0].split() if d.split('.')[0] not in ('Lean','Std','Mathlib','Init')}
    for n in files:
        require(deps[n] <= files.keys(), 'Missing imports for '+n+': '+str(deps[n]-files.keys()))
    require(len(files) == 1215, 'Wrong project module count')
    return hashes, files, deps

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check',action='store_true', help='Check distribution and imports only')
    ap.add_argument('--lean',default='lean')
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--work',type=Path,default=ROOT/'.verify')
    ap.add_argument('--fresh',action='store_true',help='Ignore the project object cache')
    args = ap.parse_args()
    hashes,files,deps = inputs()
    print('Verified input hashes, manuscript and import closure:',len(files),'modules',flush=True)
    if args.check:
        print('Inventory check only. Lean has not been run.')
        return
    require(args.jobs>=1,'Choose at least one worker')
    exe = shutil.which(args.lean)
    require(exe, 'Lean not found. Run this script in the Lake environment.')
    exe = str(Path(exe).absolute())
    version = subprocess.check_output([exe,'--version'],cwd=ROOT,encoding='utf8').strip()
    require('version 4.19.0,' in version,'Lean v4.19.0 required')
    work = args.work.resolve()
    out = work/'objects'
    out.mkdir(exist_ok=True,parents=True)
    libs = [Path(s).resolve() for s in os.environ.get('LEAN_PATH','').split(os.pathsep) if s]
    libs = [p for p in libs if p.is_dir() and p != out]
    for p in libs:
        require(not any((p/x).exists() for x in ['T1','T2','T4','JobShop','ShopModel','PaperLink','RealTimes.olean']),
                'Remove old project objects from LEAN_PATH: '+str(p))
    require(any((p/'Mathlib').is_dir() for p in libs), 'Missing Mathlib. Use lake env python verify.py')
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[out,*libs])))
    def lean(*argv):
        r = subprocess.run([exe,'-j1','-s','65536',*map(str,argv)],cwd=ROOT,env=env,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8',errors='replace')
        require(r.returncode==0 and not re.search(r'PANIC|uncaught exception|declaration uses .sorry.',r.stdout),
                'Lean failed: '+' '.join(map(str,argv))+'\n'+r.stdout)
        return r.stdout
    print(version,flush=True)
    priority = {}
    def depth(n,k):
        require(k<=len(deps),'Import cycle')
        if priority.get(n,-1)>=k:
            return
        priority[n]=k
        for d in deps[n]:
            depth(d,k+1)
    for n in files:
        depth(n,0)
    ready = {}
    def build(n):
        p=files[n]
        obj=out/Path(*n.split('.')).with_suffix('.olean')
        key=sha256((' '.join([version,hashes[p]]+[ready[x] for x in sorted(deps[n])])).encode()).hexdigest()
        tag=obj.with_suffix('.sha')
        if not args.fresh and obj.is_file() and tag.is_file() and tag.read_text('utf8')==key+' '+sha(obj):
            return key,'cached'
        obj.parent.mkdir(parents=True,exist_ok=True)
        source_root = ROOT/'src'/'Proofs' if p.parent.name=='Proofs' else ROOT/'src'
        log = lean('-R',source_root,'-o',obj,p)
        require(sha(p)==hashes[p],'Changed input: '+n)
        obj.with_suffix('.log').write_text(log,encoding='utf8')
        tag.write_text(key+' '+sha(obj),encoding='utf8')
        return key,'built'
    todo = set(files)
    running = {}
    with (work/'build.log').open('w',encoding='utf8') as log, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        print(version,file=log)
        while todo or running:
            for n in sorted(todo,key=lambda n:(-priority[n],n)):
                if len(running)>=args.jobs:
                    break
                if deps[n]<=ready.keys():
                    todo.remove(n)
                    running[pool.submit(build,n)] = n
            require(len(running)>0,'Unresolved import graph')
            for future in wait(running,return_when=FIRST_COMPLETED).done:
                n=running.pop(future)
                ready[n],mode=future.result()
                line=f'{len(ready)}/{len(files)} {mode} {n} {hashes[files[n]]}'
                print(line,file=log,flush=True)
                if len(ready)%25==0 or not todo:
                    print(line,flush=True)
    roots=sorted(set(files)-set().union(*deps.values()))
    print('Audit roots:',', '.join(roots),flush=True)
    modules=work/'modules.txt'
    modules.write_text(''.join(n+'\n' for n in sorted(files)),encoding='utf8')
    rootlist=work/'roots.txt'
    rootlist.write_text(''.join(n+'\n' for n in roots),encoding='utf8')
    audit=('import Lean\n'+''.join('import '+n+'\n' for n in roots)+
           'open Lean Elab Command\nset_option maxHeartbeats 0\nset_option maxRecDepth 6000\nrun_cmd do\n'+
           '  let env ← getEnv\n  let files : Array Name := #['+','.join(chr(96)+n for n in sorted(files))+']\n'+
           (ROOT/'checks/Audit.in').read_text('utf-8-sig')+'\n')
    for name in ['FinalT1.complete','FinalT1.theorem1','FinalT1.corollary1','FinalT2.paperStatement',
                 'FinalT2.Results.theorem2','FinalT2.Results.corollary2','JS.theorem3','JS.public_gap',
                 'JS.Code.count_exact','FinalT4.theorem4','FinalT4.theorem4_full']:
        audit+='\n#check '+name+'\n#print axioms '+name+'\n'
    (work/'Audit.lean').write_text(audit,encoding='utf8')
    for path in [work/'Audit.lean',*[ROOT/'checks'/(f+'.lean') for f in
                                     ('CheckLinks','CheckOrthogonal','CheckCounting','RoutesCheck','Results')]]:
        msg=lean(path)
        (work/(path.stem+'.log')).write_text(msg,encoding='utf8')
        if path.stem=='Audit':
            require(f'Audited {len(files)} modules' in msg,'Incomplete audit')
        print('OK',path.stem,flush=True)
    msg=lean('--run',ROOT/'checks/Replay.lean',modules,rootlist)
    (work/'Kernel.log').write_text(msg,encoding='utf8')
    require('Replayed ' in msg and f'in {len(files)} modules.' in msg,'Missing kernel result')
    require(inputs()[0]==hashes,'Source inventory changed')
    print(msg.strip().splitlines()[-1],flush=True)
    print('Verification complete.',flush=True)

if __name__ == '__main__':
    main()
