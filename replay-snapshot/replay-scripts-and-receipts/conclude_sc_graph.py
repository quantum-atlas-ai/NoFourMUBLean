"""Read the complete numeric proof and verify the six-clique obstruction on the original row maps."""
from pathlib import Path
import json,os,sys,subprocess,time
t,e=map(Path,sys.argv[1:3]);q=t/'sc175-color-proof'
while not (t/'color-numeric-whole.exit').is_file():time.sleep(4)
if int((t/'color-numeric-whole.exit').read_bytes()):sys.exit('Whole needs correction before accepting the graph')
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
with (t/'color-sixes-kernel.log').open('w') as f:
    result=subprocess.call([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','2GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build','KernelAtlas.X.SC175.ColorCertificate.Six'],cwd=q,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/'color-sixes-kernel.exit').write_text(str(result)+'\n')
sys.exit(result)
