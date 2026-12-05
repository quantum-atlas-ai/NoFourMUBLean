from pathlib import Path
import os,json,subprocess,sys,time
t,e=map(Path,sys.argv[1:3]);q=t/'sc175-color-proof'
flag=t/'sc175-color-proof-generation.exit'
while not flag.is_file():time.sleep(3)
assert int(flag.read_text())==0
subprocess.run([sys.executable,'-B','sc_color_semantics.py'],cwd=t,check=True)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
def build(key,names):
    with (t/(key+'.log')).open('w') as out:
        ret=subprocess.call([str(e),'--project','.','run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','2GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--','lake','build',*['KernelAtlas.X.SC175.ColorCertificate.'+x for x in names]],cwd=q,env=env,stdout=out,stderr=subprocess.STDOUT)
    (t/(key+'.exit')).write_text(str(ret)+'\n'); print(key,ret,flush=True)
    return ret
if build('color-numeric-pilot',['Masks0000','Sym0000','Domains0000','Covers0000']):sys.exit(1)
sys.exit(build('color-numeric-whole',['Whole']))
