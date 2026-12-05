"""Build the mixed atlas maximum consumer on the very same 97 released enclosures."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

w,q,t,e=map(Path,sys.argv[1:5])
flags=[t/'fourier97-release.exit',t/'fourier-group00-global-interface.exit']
while not all(p.exists() and p.read_text().strip()=='0' for p in flags): time.sleep(30)
qjoint=q/'.lake/mub6-joint/work/package'
wjoint=w/'.lake/mub6-joint/work/package'
real=w/'pursuits/mub6/formalization/joint'
for mod in ['SourceRow','FourierRows','SeedAnchor','FourierChart','Group00Charts','Group00Coverage']:
    src=qjoint/'MUB6Joint/Mixed'/(mod+'.lean')
    if mod=='SourceRow' or mod=='FourierRows' or mod=='SeedAnchor':
        assert src.read_bytes()==(t/(mod+'.lean')).read_bytes(),mod
    for base in [real,wjoint]:
        dst=base/'MUB6Joint/Mixed'/(mod+'.lean')
        if dst.exists(): assert dst.read_bytes()==src.read_bytes(),dst
        else: shutil.copy2(src,dst)
env=dict(os.environ,TMPDIR=str(t),PYTHONPATH=str(w/'pursuits/mub6/experiments'),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
charts=t/'authenticated-fourier97-charts'
subprocess.run([sys.executable,'-B',str(t/'export_chart_rows.py'),str(charts)],check=True,env=env)
assert (charts/'Group00.lean').read_bytes()==(qjoint/'MUB6Joint/Mixed/ChartRows/Group00.lean').read_bytes()
targets=list(charts.glob('Group*.lean'))
assert len(targets)==25
for base in [real,wjoint]:
    rowdir=base/'MUB6Joint/Mixed/ChartRows'
    rowdir.mkdir(exist_ok=True)
    for src in targets:
        dst=rowdir/src.name
        if dst.exists(): assert dst.read_bytes()==src.read_bytes(),dst
        else: shutil.copy2(src,dst)
    shutil.copy2(t/'FourierCoverage.lean',base/'MUB6Joint/Mixed/FourierCoverage.lean')
with (t/'fourier97-global.log').open('w') as f:
    result=subprocess.run([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','12GiB','--module-timeout','14400','--stage-timeout','604800','--','lake','build','MUB6Joint.Mixed.FourierCoverage'],cwd=wjoint,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/'fourier97-global.exit').write_text(str(result.returncode)+'\n')
sys.exit(result.returncode)
