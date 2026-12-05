"""One finite, locked, unchanged-source A119 replay; never certify unfinished runs."""
from pathlib import Path
import fcntl, hashlib, json, os, platform, subprocess, sys, time
R = Path('/home/timidly/qatlas-workspaces/pursue-581')
W = Path('/home/timidly/.qatlas-lean-lib/tmp/pursue-mub6-581-local')
A = W/'Sun2610-12180v1/anc'
C = A/'source_neighborhood'
D = W/'Sun2610-12180v1/replay-complete-20261010'
INC = W/'a119-prerequisites/unpacked/usr/include'
handles = []; rc = 3
with (W/'a119-complete-replay.log').open('x') as log:
 def note(s): print(s, file=log, flush=True)
 try:
  for p in [R/'.ci/pursue.lock', Path('/home/timidly/.local/state/qatlas/pursue-581/hourly-run.lock'), R/'.ci/main-cache.lock', R/'.ci/main-cache.lock.worker']:
   h=p.open('rb'); handles.append(h); fcntl.flock(h, fcntl.LOCK_EX|fcntl.LOCK_NB)
  fds=tuple(h.fileno() for h in handles)
  head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()
  note('TESTED_HEAD='+head+' PLATFORM='+platform.platform())
  files=[A/'run_cas_guarded.py', C/'a119_source_independent.py', C/'a119_independent.cpp', C/'fixed_inputs.h', C/'inputs/data/fixed_inputs.h', C/'inputs/data/input_certificate.json']
  before={p:p.read_bytes() for p in files}
  note('SCIENTIFIC_INPUTS='+json.dumps({str(p.relative_to(A)):hashlib.sha256(b).hexdigest() for p,b in before.items()}))
  assert before[C/'fixed_inputs.h']==before[C/'inputs/data/fixed_inputs.h']
  assert (INC/'boost/multiprecision/cpp_int.hpp').is_file()
  D.mkdir(exist_ok=False)
  env={k:os.environ[k] for k in ['HOME','PATH','LANG','LC_ALL','TMPDIR'] if k in os.environ}
  note('COMPILER='+subprocess.check_output(['g++','--version'],text=True).splitlines()[0])
  def run(argv, work, label, timeout):
   note('ARGV='+json.dumps(argv)+' CWD='+str(work)); t=time.monotonic()
   with (work/(label+'.stdout')).open('x') as out, (work/(label+'.stderr')).open('x') as err:
    code=subprocess.run(argv,cwd=work,env=env,stdout=out,stderr=err,pass_fds=fds,timeout=timeout).returncode
   (work/(label+'.exit')).write_text(str(code)+'\n'); note(label+'_EXIT='+str(code)+' SECONDS='+str(time.monotonic()-t))
   note((work/(label+'.stderr')).read_text()[-1400:])
   if code: raise RuntimeError(label+' failed '+str(code))
  def guard(args, seconds):
   return [sys.executable,'-B',str(A/'run_cas_guarded.py'),'--lock-file',str(W/'mub6-cas-singleton.lock'),'--rss-gib','1','--wall-seconds',str(seconds),'--',*args]
  run(guard([sys.executable,'-B',str(C/'a119_source_independent.py'),str(C/'inputs'),str(D/'source.json')],120),D,'source',140)
  source=json.loads((D/'source.json').read_text()); assert source['complete'] and source['coefficient_count']==75
  run(['g++','-O3','-std=c++17','-fno-fast-math','-ffp-contract=off','-DA119_CHECKED_128','-I'+str(INC),'-I'+str(C),str(C/'a119_independent.cpp'),'-o',str(D/'a119_checked')],D,'compile',120)
  F=D/'full'; F.mkdir()
  run(guard([str(D/'a119_checked')],1200),F,'run',1230)
  out=(F/'run.stdout').read_text(); note(out[-2000:])
  coverage=json.loads((F/'independent_coverage.json').read_text())
  assert 'COMPLETE_INDEPENDENT_FRESH_COVER' in out
  assert coverage['fresh_root'] and coverage['complete'] and not coverage['producer_checkpoint_read']
  assert coverage['nodes']==2*coverage['splits']+1
  assert all(p.read_bytes()==b for p,b in before.items()), 'SCIENTIFIC_SOURCE_DRIFT'
  assert head==subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip(), 'HEAD_DRIFT'
  note('COMPLETE_NATIVE_REPLAY='+json.dumps(coverage)); rc=0
 except BlockingIOError: note('BUSY: no replay started')
 except subprocess.TimeoutExpired as e: rc=124; note('TIMEOUT='+str(e))
 except Exception as e: rc=1; note('FAILURE='+repr(e))
 finally:
  note('FINAL_EXIT='+str(rc)); (W/'a119-complete-replay.exit').write_text(str(rc)+'\n')
