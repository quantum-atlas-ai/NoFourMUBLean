"""Keep the unchanged geometric endpoint available if the leaner source factorization fails."""
from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,time
w,t,e=map(Path,sys.argv[1:4]);dest=w/'.lake/mub6-upstream/kernel_atlas/lean/KernelAtlas/X/SC175'
flags=['factored-release-physics','factored-release-dense04','factored-release-radius']
while True:
 state={name:(t/(name+'.exit')).read_text().strip() for name in flags if (t/(name+'.exit')).exists()}
 if state.get('factored-release-radius')=='0':sys.exit(0)
 if any(x!='0' for x in state.values()):break
 time.sleep(15)
# The specialized native layouts have the original declarations, incoming and outgoing hint suffixes.
base=t/'sc175-physical-segments';source=t/'sc175-concat/KernelAtlas/X/SC175';fingerprints=json.loads((t/'sc175-concat-fingerprints.json').read_bytes())
for cell in sorted(fingerprints):
 physical=dest/'Subslabs'/(cell+'.lean');replacement=base/'Subslabs'/physical.name
 assert physical.read_bytes() in [(source/'Subslabs'/physical.name).read_bytes(), replacement.read_bytes()]
 for f in (base/'PhysicalParts'/cell).glob('*.lean'):
  target=dest/'PhysicalParts'/cell/f.name;target.parent.mkdir(exist_ok=True,parents=True)
  if target.exists():assert target.read_bytes()==f.read_bytes()
  else:shutil.copy2(f,target)
 if physical.read_bytes()!=replacement.read_bytes():
  tmp=physical.with_suffix('.checked-layout');shutil.copy2(replacement,tmp);os.replace(tmp,physical)
k='sc175-bounded-all';assert not (t/(k+'.exit')).exists()
p=w/'.lake/mub6-joint/work/package';env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
with (t/(k+'.log')).open('w') as f:
 rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','8GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','43200','--stage-timeout','604800','--','lake','build','MUB6Joint.Mixed.FourierGroup00'],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/(k+'.exit')).write_text(str(rc)+'\n');sys.exit(rc)
