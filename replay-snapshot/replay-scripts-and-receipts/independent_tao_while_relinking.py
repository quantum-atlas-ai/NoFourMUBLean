"""Continue the numbered Tao ranges while the first-seed aggregate rebuilds missing historical objects."""
from pathlib import Path
import fcntl,json,os,subprocess,sys
w,r,t,e=map(Path,sys.argv[1:5]);delivery=t/'finite-progress';doc=Path('pursuits/mub6/notes/tao-original-refinements/named-local-continuation.json')
mixed=t/'tao023-graph034.exit';stage=t/'snapshot/generators/stage_tao_local.py';assert stage.is_file()
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800',PATH=str(e.parent)+os.pathsep+os.environ['PATH'])
with (t/'tao-while-relinking.lock').open('a') as ownership:
 fcntl.flock(ownership,fcntl.LOCK_EX)
 while not mixed.exists():
  i=json.loads((delivery/doc).read_bytes())['batches'][-1]['batch']+1
  if i>=56:break
  binding=t/f'tao-local{i:03}-inputs.json'
  if not binding.exists():subprocess.run([sys.executable,'-B',stage,str(i),binding],cwd=r,env=env,check=True)
  inputs=json.loads(binding.read_bytes());assert inputs['batch']==i
  key=f'tao-while-relinking-{i:03}'
  with (t/(key+'.log')).open('w') as log:
   rc=subprocess.call([e,'run','--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','10800','--stage-timeout','604800','--','lake','build',*inputs['job']['modules']],cwd=r,env=env,stdout=log,stderr=subprocess.STDOUT)
  (t/(key+'.exit')).write_text(str(rc)+'\n')
  if rc:sys.exit(rc)
  subprocess.run([sys.executable,'-B',t/'collect_tao.py',t,r,delivery,str(i),key],cwd=r,env=env,check=True)
  with (t/'local-delivery.lock').open('a') as integrate:
   fcntl.flock(integrate,fcntl.LOCK_EX)
   if json.loads((w/doc).read_bytes())['batches'][-1]['batch']<i:
    subprocess.run([sys.executable,'-B',t/'integrate_finite.py',w,r,delivery],cwd=t,env=env,check=True)
  print('Verified Tao batch independently of the first geometry rebuild',i,flush=True)
print('Numbered Tao continuation handed back to the combined receiver',flush=True)
