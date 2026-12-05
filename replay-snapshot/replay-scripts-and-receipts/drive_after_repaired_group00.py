from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys
import time

w, *extra, t, e = map(Path, sys.argv[1:])
assert len(extra) in (0,1) and (not extra or extra[0].name == "mub6-certified-cubic-20261202")
p=w/'.lake/mub6-joint/work/package'
flag=t/'sc175-bounded-all.exit'
while not flag.is_file():
    time.sleep(20)
assert int(flag.read_text())==0,flag.read_text()
log=(t/'sc175-bounded-all.log').read_text()
assert re.search(r"'MUB6Joint\.MixedFourier\.group00_excludes' depends on axioms:",log)
assert "Build completed successfully" in log
roots=p/'.lake/build/lib/lean/MUB6Joint/Mixed'
assert (roots/'FourierGroup00.olean').stat().st_size>0
source=w/'QatlibOpenQuestions/OpenQuestions/MUB6/FourierSeedEnclosures'
candidate=t/'generated-97-candidate'
assert len(list(candidate.glob('*.lean')))==26
assert (source/'Group00.lean').read_bytes()==(candidate/'Group00.lean').read_bytes()
for f in candidate.glob('*.lean'):
    dst=source/f.name
    assert not dst.exists() or dst.read_bytes()==f.read_bytes(),dst
subprocess.run([sys.executable,'-B',str(w/'pursuits/mub6/experiments/export_fourier_seed_enclosures.py'),str(source)],check=True)
assert all((source/f.name).read_bytes()==f.read_bytes() for f in candidate.glob('*.lean'))
for dest in [w/'pursuits/mub6/formalization/joint',p]:
    shutil.copy2(t/'Fourier97.lean',dest/'MUB6Joint/Mixed/Fourier97.lean')
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR="/run/user/1002",DBUS_SESSION_BUS_ADDRESS="unix:path=/run/user/1002/bus",QATLIB_POOL_WAIT_TIMEOUT="172800")
proc=subprocess.run([str(e),"--project",".","run","--no-prepare","--allow-local-heavy","--jobs","1","--lean-threads","1","--memory-budget","12GiB","--module-timeout","14400","--stage-timeout","604800","--","lake","build","QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Whole","MUB6Joint.Mixed.Fourier97"],cwd=p,env=env)
(t/"fourier97-release.exit").write_text(str(proc.returncode)+"\n")
sys.exit(proc.returncode)
