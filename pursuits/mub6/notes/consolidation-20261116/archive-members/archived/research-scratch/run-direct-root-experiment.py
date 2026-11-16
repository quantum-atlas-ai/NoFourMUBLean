"""Run the finite new-arithmetic experiment after the actual Lean locks are free."""
from pathlib import Path
import fcntl,hashlib,json,os,subprocess,sys,time
R=Path('/home/timidly/qatlas-workspaces/pursue-581');W=Path('/home/timidly/.qatlas-lean-lib/tmp/pursue-mub6-581-local');hs=[];rc=1
with (W/'direct-root-experiment.log').open('x') as log:
 def note(x):print(x,file=log,flush=True)
 try:
  for p in [R/'.ci/pursue.lock',Path('/home/timidly/.local/state/qatlas/pursue-581/hourly-run.lock'),R/'.ci/main-cache.lock',R/'.ci/main-cache.lock.worker']:
   h=p.open('rb');hs.append(h);fcntl.flock(h,fcntl.LOCK_EX|fcntl.LOCK_NB)
  fds=tuple(h.fileno() for h in hs);script=W/'a119-direct-root-predicates.py'
  root=W/'Sun2610-12180v1/replay-complete-20261010/full/independent_roots.jsonl'
  data=W/'Sun2610-12180v1/anc/source_neighborhood/inputs/data/input_certificate.json'
  originals={p:p.read_bytes() for p in [script,root,data]}
  note('HEAD='+subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip())
  note('SCIENTIFIC_INPUTS='+json.dumps({str(p):hashlib.sha256(b).hexdigest() for p,b in originals.items()}))
  args=[sys.executable,'-B',str(W/'Sun2610-12180v1/anc/run_cas_guarded.py'),
   '--lock-file',str(W/'mub6-cas-singleton.lock'),'--rss-gib','1','--wall-seconds','120',
   '--',sys.executable,'-B',str(script)]
  note('ARGV='+json.dumps(args));start=time.monotonic()
  rc=subprocess.run(args,cwd=W,stdout=log,stderr=log,pass_fds=fds,timeout=140,
   env={k:os.environ[k] for k in ['PATH','HOME','LANG','LC_ALL','TMPDIR'] if k in os.environ}).returncode
  note('GUARD_EXIT='+str(rc)+' SECONDS='+str(time.monotonic()-start))
  assert all(p.read_bytes()==b for p,b in originals.items()),'INPUT_DRIFT'
  note('SCOPE: exact proposed predicates only; no new formal coverage claim.')
 except BlockingIOError:rc=3;note('BUSY: did not overlap a real run')
 except Exception as e:rc=1;note(repr(e))
 finally:note('FINAL_EXIT='+str(rc));(W/'direct-root-experiment.exit').write_text(str(rc)+'\n')
