"""Replay the standalone dense-bin diagnostic after the nonduplicated seed-tree consumer."""
from pathlib import Path
import os,subprocess,sys,time,shutil
q,t,e=map(Path,sys.argv[1:4]); project=q/'.lake/mub6-joint/work/package'
while not (t/'certified-first-seed.exit').exists(): time.sleep(45)
src=t/'seed-replay-fix/RecursiveBin.lean'
shutil.copy2(src,project/'MUB6Joint/Seed0Native/RecursiveBin.lean')
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='86400')
with (t/'standalone-dense-bin.log').open('w') as f:
    code=subprocess.call([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','8GiB','--module-timeout','10800','--stage-timeout','86400','--','lake','build','MUB6Joint.Seed0Native.RecursiveBin'],cwd=project,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/'standalone-dense-bin.exit').write_text(str(code)+'\n')
sys.exit(code)
