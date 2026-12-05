"""One finite, locked research probe with actual source/exit evidence."""
from pathlib import Path
import fcntl, json, os, subprocess, sys, time
R=Path('/home/timidly/qatlas-workspaces/pursue-581')
W=Path('/home/timidly/.qatlas-lean-lib/tmp/pursue-mub6-581-local')
name,label=sys.argv[1:3]
assert name.isalnum() and label.replace('-','').isalnum()
p=W/(name+'.lean'); before=p.read_bytes()
with (W/(label+'.log')).open('x') as log:
 def note(x): print(x,file=log,flush=True)
 handles=[]; rc=3
 try:
  for path in [R/'.ci/pursue.lock',Path('/home/timidly/.local/state/qatlas/pursue-581/hourly-run.lock'),R/'.ci/main-cache.lock',R/'.ci/main-cache.lock.worker']:
   h=path.open('rb'); handles.append(h); fcntl.flock(h,fcntl.LOCK_EX|fcntl.LOCK_NB)
  fds=tuple(h.fileno() for h in handles)
  head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()
  lp=subprocess.check_output([str(R/'.ci/lean/bin/lake'),'--no-cache','env','printenv','LEAN_PATH'],cwd=R,text=True,pass_fds=fds).strip()
  env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(W),str(W/'research-build'),lp]))
  cmd=[str(R/'.ci/lean/bin/lean'),'--trust=0','-DautoImplicit=false','-DwarningAsError=true','--root='+str(W),str(p),'-o',str(p.with_suffix('.olean'))]
  note('HEAD='+head); note('ARGV='+json.dumps(cmd)); start=time.monotonic()
  try: rc=subprocess.run(cmd,cwd=R,env=env,stdout=log,stderr=log,pass_fds=fds,timeout=420).returncode
  except subprocess.TimeoutExpired: rc=124
  note('SECONDS='+str(time.monotonic()-start))
  if p.read_bytes()!=before or head!=subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip(): rc=125; note('INPUT_DRIFT')
 except BlockingIOError: note('BUSY: no overlapping check started')
 except Exception as e: rc=1; note(repr(e))
 finally:
  note('EXIT='+str(rc)); (W/(label+'.exit')).write_text(str(rc)+'\n')
print('PROBE_EXIT='+str(rc),flush=True)
