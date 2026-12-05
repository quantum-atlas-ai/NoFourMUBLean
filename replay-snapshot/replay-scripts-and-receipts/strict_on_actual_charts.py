"""Apply all four scalar theorems to the same independently verified original source charts."""
import json,os,shutil,subprocess,time,sys
from pathlib import Path
w,t,e=map(Path,sys.argv[1:4]);q=t.parent/'mub6-fourier-strict-20261203';project=q/'.lake/mub6-joint/work/package';mod='MUB6Joint.Mixed.Group00Strict'
while not all((t/f'strict-qa-physical-{n}.exit').is_file() for n in [2346,2569,2598,2634,2728]):time.sleep(15)
assert all(int((t/f'strict-qa-physical-{n}.exit').read_text())==0 for n in [2346,2569,2598,2634])
for p in ['Mixed/Core','Mixed/FourierMethod','Mixed/FourierChecked','Mixed/FourierChart','Mixed/SourceRow','Mixed/ChartRows/Group00','Mixed/Group00Charts','FourierEnclosureGeometry']:
 rel=Path('MUB6Joint')/(p+'.lean');src=w/'pursuits/mub6/formalization/joint'/rel;dst=project/rel
 dst.parent.mkdir(exist_ok=True,parents=True)
 if dst.exists():assert src.read_bytes()==dst.read_bytes()
 else:shutil.copy2(src,dst)
src=t/'Group00Strict.lean';dst=project/'MUB6Joint/Mixed/Group00Strict.lean';shutil.copy2(src,dst)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
with (t/'strict-qa-source-charts.log').open('w') as f:
 ret=subprocess.call([str(e),'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build',mod],cwd=project,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/'strict-qa-source-charts.exit').write_text(str(ret)+'\n')
sys.exit(ret)
