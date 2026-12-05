"""Schedule the actual pilot cap consumer and the two reciprocal transfers independently of analytic C1."""
import hashlib,os,shutil,subprocess,sys,time
from pathlib import Path
w,t,e=map(Path,sys.argv[1:4]);q=t.parent/'mub6-fourier-strict-20261203';p=q/'.lake/mub6-joint/work/package';qa=t/'group00-geometry-qa'
def wait(path):
 while not path.exists():time.sleep(12)
 return path.read_text().strip()
def put(a,b):
 b.parent.mkdir(parents=True,exist_ok=True)
 if b.exists():assert a.read_bytes()==b.read_bytes(),b
 else:shutil.copy2(a,b)
for n in [2346,2569,2598,2634,2728]:wait(t/f'strict-qa-physical-{n}.exit')
if all((t/f'strict-qa-physical-{n}.exit').read_text().strip()=='0' for n in [2346,2569,2598,2634]):
 wait(t/'strict-qa-source-charts.exit')
wait(t/'pilot-c1-caps-repaired.exit')
rel=Path('QatlibOpenQuestions/OpenQuestions/MUB6/PolarAtlasBatch')
for f in (qa/rel).rglob('*.lean'):put(f,q/f.relative_to(qa))
for n in ['Core','FourierChart','FourierChecked','FourierRows','SourceRow','RecordFree','SeedAnchor','Atlas','EdgeXAtlas','Transfer','Greatest','Group00Coverage','Group00Charts','FourierMethod','ChartRows/Group00']:
 file=Path('MUB6Joint/Mixed')/(n+'.lean');put(w/'pursuits/mub6/formalization/joint'/file,p/file)
put(qa/'MUB6Joint/Mixed/Group00Caps.lean',p/'MUB6Joint/Mixed/Group00Caps.lean')
put(t/'Group00CapTransfers.lean',p/'MUB6Joint/Mixed/Group00CapTransfers.lean')
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
def build(name,target):
 with (t/(name+'.log')).open('w') as f:
  rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build',target],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
 (t/(name+'.exit')).write_text(str(rc)+'\n');print(name,rc,flush=True);return rc
build('group00-cap-global-repaired','MUB6Joint.Mixed.Group00CapTransfers')
if wait(t/'pilot-physical-t0.exit')!='0':sys.exit('exact same-corner proof needs repair')
s=t/'group00-source-t0'
for f in s.rglob('*.lean'):
 r=f.relative_to(s);put(f,(p if r.parts[0]=='MUB6Joint' else q)/r)
put(t/'Group00Reciprocal.lean',p/'MUB6Joint/Mixed/Group00Reciprocal.lean')
sys.exit(build('group00-reciprocal-global','MUB6Joint.Mixed.Group00Reciprocal'))
