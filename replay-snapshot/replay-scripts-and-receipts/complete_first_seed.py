"""Join the successfully replayed physical rows and original bin tree on their published source files."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
q,r,t,e=map(Path,sys.argv[1:5])
joint=q/'.lake/mub6-joint/work/package'
flag=t/'first-seed-complete-tree.exit'
prefix=t/'finite-progress/pursuits/mub6/notes/seed0-pair-rows-local-continuation.json'
while not flag.is_file() or json.loads(prefix.read_bytes())['batches'][-1]['batch']<34:
    if flag.is_file() and int(flag.read_text())!=0:
        raise RuntimeError('first tree requires repair')
    time.sleep(30)
assert int(flag.read_text())==0
doc=json.loads(prefix.read_bytes())
last=doc['batches'][-1]
assert last['batch']==34 and last['stop']==741*740//2
assert any(out['module'].endswith('.AllRows') for out in last['outputs'])
for name,digest in last['project_sources'].items():
    f,dst=r/name,q/name
    assert hashlib.sha256(f.read_bytes()).hexdigest()==digest,name
    if dst.exists(): assert dst.read_bytes()==f.read_bytes(),name
    else:
        dst.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(f,dst)
consumer=t/'snapshot/joint/MUB6Joint/CertifiedFirstSeed.lean'
dst=joint/'MUB6Joint/CertifiedFirstSeed.lean'
if not dst.exists(): shutil.copy2(consumer,dst)
assert dst.read_bytes()==consumer.read_bytes()
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
with (t/'certified-first-seed.log').open('w') as log:
    done=subprocess.run([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','8GiB','--module-timeout','10800','--stage-timeout','604800','--','lake','build','MUB6Joint.CertifiedFirstSeed'],cwd=joint,env=env,stdout=log,stderr=subprocess.STDOUT)
(t/'certified-first-seed.exit').write_text(str(done.returncode)+'\n')
sys.exit(done.returncode)
