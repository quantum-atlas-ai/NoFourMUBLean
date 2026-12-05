from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time

q,t,e=map(Path,sys.argv[1:4])
project=q/'.lake/mub6-joint/work/package'
guard=Path('/proc/220122/cmdline')
while guard.exists():
    try:
        if b'MUB6Joint.Mixed.FourierChart' not in guard.read_bytes(): break
    except FileNotFoundError:
        break
    time.sleep(15)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='86400')
def build(log,*modules):
    args=[str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','8GiB','--module-timeout','10800','--stage-timeout','604800','--','lake','build',*modules]
    with (t/(log+'.log')).open('w') as f:
        code=subprocess.call(args,cwd=project,env=env,stdout=f,stderr=subprocess.STDOUT)
    (t/(log+'.exit')).write_text(str(code)+'\n')
    return code
build('fourier-group00-global-interface','MUB6Joint.Mixed.FourierRows','MUB6Joint.Mixed.Group00Coverage')
new=t/'seed0-reviewed'
while not (t/'seed0-reviewed.exit').exists(): time.sleep(10)
assert int((t/'seed0-reviewed.exit').read_text())==0
ref=t/'snapshot/joint/MUB6Joint/Seed0Native'
changed=json.loads((t/'composed-slab-inputs.json').read_bytes())
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
slabs=sorted(new.glob('Slab*.lean'))
assert len(slabs)==144
for f in slabs:
    if f.stem in changed:
        before,after=changed[f.stem]
        assert sha(ref/f.name)==before and sha(f)==after
    else:
        assert f.read_bytes()==(ref/f.name).read_bytes(),f.name
assert (new/'Whole.lean').read_bytes()==(ref/'Whole.lean').read_bytes()
for f in [*slabs,new/'Whole.lean']:
    dest=project/'MUB6Joint/Seed0Native'/f.name
    if not dest.exists() or dest.read_bytes()!=f.read_bytes(): shutil.copy2(f,dest)
helper=project/'MUB6Joint/HintSteps.lean'
assert helper.read_bytes()==(t/'HintSteps.lean').read_bytes()
sys.exit(build('first-seed-complete-tree','MUB6Joint.Seed0Native.Whole'))
