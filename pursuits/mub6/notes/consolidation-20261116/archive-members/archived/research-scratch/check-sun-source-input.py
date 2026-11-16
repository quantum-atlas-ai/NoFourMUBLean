"""Read-only scientific inputs, fresh outputs and bounded actual replay of an inspected source checker."""
from pathlib import Path
import fcntl,hashlib,json,os,subprocess,sys,time
R=Path('/home/timidly/qatlas-workspaces/pursue-581');W=Path('/home/timidly/.qatlas-lean-lib/tmp/pursue-mub6-581-local')
A=W/'Sun2610-12180v1/anc';D=W/'Sun2610-12180v1/replay-source-input'
hs=[]
for p in [R/'.ci/pursue.lock',Path('/home/timidly/.local/state/qatlas/pursue-581/hourly-run.lock'),R/'.ci/main-cache.lock',R/'.ci/main-cache.lock.worker']:
 h=p.open('rb');hs.append(h);fcntl.flock(h,fcntl.LOCK_EX|fcntl.LOCK_NB)
fds=tuple(h.fileno() for h in hs); D.mkdir(exist_ok=False)
inputs=[A/'run_cas_guarded.py',A/'source_neighborhood/a119_source_independent.py',A/'source_neighborhood/inputs/data/input_certificate.json',A/'source_neighborhood/inputs/data/fixed_inputs.h',A/'source_neighborhood/fixed_inputs.h']
assert inputs[-1].read_bytes()==inputs[-2].read_bytes()
identities={str(p.relative_to(A)):hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}
cmd=[sys.executable,'-B',str(inputs[0]),'--lock-file',str(W/'mub6-cas-singleton.lock'),'--rss-gib','1','--wall-seconds','120','--',sys.executable,'-B',str(inputs[1]),str(A/'source_neighborhood/inputs'),str(D/'source_input_verification.json')]
env={k:os.environ[k] for k in ['PATH','HOME','LANG','LC_ALL','TMPDIR'] if k in os.environ}
head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()
print('RESEARCH_HEAD='+head+' INPUT_VERSION=arXiv:2610.12180v1',flush=True)
print('ARGV='+json.dumps(cmd),flush=True);print('EXPLICIT_SCIENTIFIC_INPUT_SHA256='+json.dumps(identities),flush=True)
start=time.monotonic()
with (D/'stdout.txt').open('x') as stdout,(D/'guard.stderr').open('x') as stderr:
 rc=subprocess.run(cmd,cwd=A.parent,env=env,stdout=stdout,stderr=stderr,pass_fds=fds,timeout=140).returncode
print((D/'stdout.txt').read_text());print((D/'guard.stderr').read_text())
print('ACTUAL_GUARD_EXIT='+str(rc)+' SECONDS='+str(time.monotonic()-start),flush=True)
(D/'exit.txt').write_text(str(rc)+'\n')
assert rc==0
result=json.loads((D/'source_input_verification.json').read_text())
assert result['complete'] is True and result['coefficient_count']==75 and result['header_canonical_equality'] is True
assert identities=={str(p.relative_to(A)):hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}
print('SOURCE_INPUT_REPLAY_PASS; root validation, full coverage, Lean formalization NOT performed.',flush=True)
