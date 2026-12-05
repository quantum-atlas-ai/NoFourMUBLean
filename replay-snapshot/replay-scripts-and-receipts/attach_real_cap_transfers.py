"""Consume the four tested source sphere theorems in the actual joint maximum consumer."""
import json,shutil,sys,os,subprocess,time
from pathlib import Path
w,t,e=map(Path,sys.argv[1:4]);q=t.parent/'mub6-fourier-strict-20261203';p=q/'.lake/mub6-joint/work/package'
while not (t/'strict-qa-source-charts.exit').is_file():time.sleep(15)
if not (t/'pilot-c1-and-caps.exit').is_file() or (t/'pilot-c1-and-caps.exit').read_text().strip()!='0':sys.exit('the four sphere sources still require a kernel readback')
def put(src,dst):
 dst.parent.mkdir(exist_ok=True,parents=True)
 if dst.exists():assert src.read_bytes()==dst.read_bytes(),dst
 else:shutil.copy2(src,dst)
extra=t/'group00-geometry-qa';rel=Path('QatlibOpenQuestions/OpenQuestions/MUB6/PolarAtlasBatch')
for f in (extra/rel).rglob('*.lean'):put(f,q/f.relative_to(extra))
for file in (w/'pursuits/mub6/formalization/joint/MUB6Joint/Mixed').glob('*.lean'):
 if file.stem in ['Core','FourierChart','FourierChecked','FourierRows','SourceRow','RecordFree','SeedAnchor','Atlas','EdgeXAtlas','Transfer','Greatest','Group00Coverage','Group00Charts','FourierMethod']:
    put(file,p/'MUB6Joint/Mixed'/file.name)
for name in ['Group00Scalars','Group00Caps']:
 put(extra/'MUB6Joint/Mixed'/(name+'.lean'),p/'MUB6Joint/Mixed'/(name+'.lean'))
put(t/'Group00CapTransfers.lean',p/'MUB6Joint/Mixed/Group00CapTransfers.lean')
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
with (t/'group00-cap-global.log').open('w') as f:
 rc=subprocess.call([str(e),'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build','MUB6Joint.Mixed.Group00CapTransfers'],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/'group00-cap-global.exit').write_text(str(rc)+'\n');sys.exit(rc)
