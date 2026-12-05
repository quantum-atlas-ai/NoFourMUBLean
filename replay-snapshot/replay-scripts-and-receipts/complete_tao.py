"""Build the Tao orbit obstruction when the three cumulative classifications are certified."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import time

r,w,t,e=map(Path,sys.argv[1:5])
receipt=t/'finite-progress/pursuits/mub6/notes/tao-original-refinements/named-local-continuation.json'
while True:
    try: data=json.loads(receipt.read_bytes())
    except json.JSONDecodeError:
        time.sleep(10)
        continue
    if data['batches'][-1]['batch']==55: break
    time.sleep(30)
assert data['batches'][-1]['level']==96 and data['batches'][-1]['stop']==261120
done={item['module'].split('.')[-1] for batch in data['batches'] for item in batch['outputs']}
assert {'All24','All48','All96','Terminal'}<=done
src=w/'pursuits/mub6/sources/no-four-mubs'
up=r/'.lake/mub6-upstream'
expected=(src/'port-435/lakefile.toml').read_text()
convert=runpy.run_path(str(src/'materialize.py'))['joint_lakefile']
fixed=convert(expected)
config=up/'lakefile.toml'
if config.read_text()==expected: config.write_text(fixed)
assert config.read_text()==fixed
project=r/'.lake/mub6-joint/work/package'
for source in [t/'snapshot/joint/MUB6Joint/TaoColumns.lean',t/'TaoExclusion.lean']:
    dest=project/'MUB6Joint'/source.name
    if not dest.exists(): shutil.copy2(source,dest)
    assert dest.read_bytes()==source.read_bytes(),dest
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
with (t/'tao-orbit-kernel.log').open('w') as f:
    result=subprocess.run([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','8GiB','--module-timeout','14400','--stage-timeout','604800','--','lake','build','MUB6Joint.TaoExclusion'],cwd=project,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/'tao-orbit-kernel.exit').write_text(str(result.returncode)+'\n')
sys.exit(result.returncode)
