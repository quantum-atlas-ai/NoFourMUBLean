"""Test four pilot sign ingredients in the same locked mathlib environment as their source enclosures."""
import os,re,subprocess,sys,shutil,time
from pathlib import Path
w,t,e=map(Path,sys.argv[1:4]);src=t/'pilot-signed-physical';p=t/'group00-geometry-qa'
todo=[f'MUB6Joint.SideSigns.{name}' for name in ['Box','Spectrum','Seed2346Right.Trig00']];seen=set()
while todo:
 n=todo.pop()
 if n in seen:continue
 seen.add(n);path=Path(*n.split('.')).with_suffix('.lean');f=(src if n.startswith('MUB6Joint.SideSigns.') else w)/path
 dest=p/path;dest.parent.mkdir(exist_ok=True,parents=True)
 if dest.exists():assert dest.read_bytes()==f.read_bytes(),dest
 else:shutil.copy2(f,dest)
 for dep in re.findall(r'^(?:public )?import ([\w.]+)',f.read_text(),re.M):
  if dep.startswith(('QatlibOpenQuestions.','MUB6Joint.SideSigns.')):todo.append(dep)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800',PATH=os.pathsep.join([str(e.parent),str(Path.home()/'.elan/bin'),os.environ['PATH']]))
tag='pilot-signed-kernel-pass1'
with (t/(tag+'.log')).open('w') as out:
 rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','14400','--stage-timeout','604800','--','lake','build',*('MUB6Joint.SideSigns.'+k for k in ['Spectrum','Box','Seed2346Right.Trig00'])],cwd=p,env=env,stdout=out,stderr=subprocess.STDOUT)
(t/(tag+'.exit')).write_text(str(rc)+'\n');sys.exit(rc)
