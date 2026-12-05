"""Verify an additional dense published physical cell with the exact factored numerical declarations."""
import os,sys,subprocess,time
from pathlib import Path
t,e=map(Path,sys.argv[1:3])
while True:
 files=[f for f in sorted(t.glob('sc175-light-pilot*.exit')) if f.read_text().strip()=='0' and 'Build completed successfully' in f.with_suffix('.log').read_text()]
 if files:break
 time.sleep(5)
q=t/'sc175-light-qa';env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
with (t/'sc175-light-physical-cell04.log').open('w') as f:
    result=subprocess.call([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build','KernelAtlas.X.SC175.Subslabs.Cell00_04'],cwd=q,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/'sc175-light-physical-cell04.exit').write_text(str(result)+'\n');sys.exit(result)
