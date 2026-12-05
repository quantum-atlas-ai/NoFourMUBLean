"""Attach each jointly completed pair of named receipts to the existing local research branch."""
from pathlib import Path
import fcntl,json,re,subprocess,sys,time
w,r,t=map(Path,sys.argv[1:4])
store=t/'finite-progress'
g=Path('pursuits/mub6/notes/seed0-pair-rows-local-continuation.json')
o=Path('pursuits/mub6/notes/tao-original-refinements/named-local-continuation.json')
def num(base,file):
    return json.loads((base/file).read_bytes())['batches'][-1]['batch']
while True:
    current=(num(store,g),num(store,o))
    prior=(num(w,g),num(w,o))
    if current!=prior:
        good=re.findall(r'^Verified ([a-z\d-]+)$',(t/'remaining-batches-4g.log').read_text(),re.M)
        if good and all((n==p or f'{name}{n:03}' in good[-1]) for n,p,name in zip(current,prior,['graph','tao'])):
            with (t/'local-delivery.lock').open('a') as lock:
                fcntl.flock(lock,fcntl.LOCK_EX)
                subprocess.run([sys.executable,'-B',str(t/'integrate_finite.py'),str(w),str(r),str(store)],check=True)
            print('Integrated',current,flush=True)
    if (num(w,g),num(w,o))==(34,55):break
    time.sleep(30)
