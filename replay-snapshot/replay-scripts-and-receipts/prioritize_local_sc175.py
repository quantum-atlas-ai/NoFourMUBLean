"""Let SC175 take a shared-pool slot before resubmitting supplementary, still-unstarted analytic checks."""
from pathlib import Path
import concurrent.futures,os,subprocess,time,sys
from continue_proofs_dec03 import t,env,build,strict_charts,call,w,e
system=['systemctl','--user'];py=str(t.parent/'mub6-t1t3-env-20261201/bin/python');r=t/'group00-geometry-qa';strict=t.parent/'mub6-fourier-strict-20261203/.lake/mub6-joint/work/package'
def numeric_gram():
 for n in [2346,2569,2598,2634]:build(f'pilot-jacobian-gram-{n}',r,[f'MUB6Joint.PilotGram.Seed{n}'])
def physical_gram():
 for n in [2346,2569,2598,2634]:build(f'pilot-actual-frozen-gram-{n}',r,[f'MUB6Joint.PilotGram.Stored{n}'])
def strict_rows():
 build('strict-table-rational-consumer-v2',strict,['MUB6Joint.FourierTableChecks']);strict_charts()
def run(s):return lambda:subprocess.run([sys.executable,'-Bu',t/s],cwd=t,env=env,check=True)
jobs=[
 ('four-pilot-gram','pilot-jacobian-gram-2569',numeric_gram),
 ('original-normal-derivative','pilot-actual-frozen-gram-2346',physical_gram),
 ('eight-pilot-side-boxes','source-signs-2346',run('actual_eight_side_boxes.py')),
 ('pilot-native-signs','native-signature-formula',run('continue_pilot_signed_consumers.py')),
 ('strict-table-b','strict-table-rational-consumer-v2',strict_rows),
 ('pilot-gram-sources','real-gram-source-identity',run('schedule_source_regeneration_pilot_gram.py')),
 ('first-physical-source-replay','first-source-repro-all144',run('schedule_first_source_repro.py')),
 ('affine-caps-denominator','pilot-physical-t0-v3',lambda:build('pilot-physical-t0-v3',r,['MUB6Joint.Mixed.Group00T0'])),
]
def started(name):
 f=t/(name+'.log')
 return f.is_file() and 'Running as unit: qatlib-lean-build-' in f.read_text()
primary=['factored-release-physics','shared-slab-geometry','four-original-sc175-continuous']
if any(map(started,primary)):sys.exit(0)
deferred=[]
for unit,k,action in jobs:
 name='mub6-pr1946-'+unit+'.service';f=t/(k+'.log');flag=t/(k+'.exit')
 if flag.exists() or not f.is_file():continue
 s=f.read_text()
 if 'LOCAL_ADMISSION ' not in s or 'Running as unit:' in s:continue
 pid=subprocess.run([*system,'show',name,'-p','MainPID','--value'],env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
 if pid.returncode or not pid.stdout.strip().isdigit() or int(pid.stdout.strip())<2:continue
 # A service containing an admitted build or any unrelated subprocess is left to finish.
 d=Path('/proc')/pid.stdout.strip()
 try:
  offspring=(d/'task'/pid.stdout.strip()/'children').read_text().split()
  if len(offspring)!=1:continue
  c=Path('/proc')/offspring[0]
  if (c/'comm').read_text().strip()!='qatlib-env' or (c/'task'/c.name/'children').read_text().strip():continue
  if (c/'fd/1').resolve()!=f.resolve() or name not in (c/'cgroup').read_text():continue
  if (c/'wchan').read_text().strip()!='hrtimer_nanosleep' or started(k):continue
 except OSError:continue
 deferred.append((k,action))
 subprocess.run([*system,'stop',name],env=env,check=True)
 print('Deferred queued supplementary target',k,flush=True)
while deferred and not any(map(started,primary)):time.sleep(4)
print('SC175 primary admitted; returning every deferred target to the original local pool.',flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=max(1,len(deferred))) as pool:
 fs={pool.submit(action):k for k,action in deferred}
 for f in concurrent.futures.as_completed(fs):
  try:f.result()
  except Exception as ex:print('Named follow-up requires checking:',fs[f],repr(ex),flush=True)
