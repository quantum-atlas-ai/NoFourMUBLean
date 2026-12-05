"""Construct a receipt only after the supervisor, process controller, and sampler have exited."""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json,re,subprocess
t=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201')
w=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-library-20261201')
out=w/'pursuits/mub6/sources/no-four-mubs'
def hashfile(p):
    return sha256(p.read_bytes()).hexdigest()
def utc(p):
    return datetime.fromisoformat(p.read_text().strip()).astimezone(timezone.utc).isoformat(timespec='seconds').replace('+00:00','Z')
def stamp(i):
    return datetime.fromtimestamp(i, tz=timezone.utc).isoformat(timespec='seconds').replace('+00:00','Z')
prefix=t/'native-recordfree-fresh'
log=prefix.with_suffix('.log')
code=int(prefix.with_suffix('.exit').read_text())
finish=utc(prefix.with_suffix('.finish'))
resource=t/'native-recordfree-fresh-resource.jsonl'
samples=[json.loads(l) for l in resource.read_text().splitlines()]
base=json.loads((out/'native-global-verification.json').read_text())
source=json.loads((out/'native-maxima-verification.json').read_text())
project=t/'no-four'
names=['PublishedThree','ThreeMatrixBases','Global','Greatest','OrthonormalMaximum','RecordFree','RecordFreeMaximum']
frozen=t/'recordfree-fresh-objects'
moduli={}
for name in names:
    src=project/'lean/NoFourMUBs/OQ'/f'{name}.lean'
    before=hashfile(frozen/f'{name}.olean')
    after=hashfile(project/'.lake/build/lib/lean/NoFourMUBs/OQ'/f'{name}.olean')
    if before!=after:
        raise ValueError(f'changed input: {name}')
    moduli[name]={'source_sha256':hashfile(src),'olean_sha256':before}
checkpoint=re.search(r'LOCAL_CHECKPOINT (\{[^\n]+\})',log.read_text())
scope=samples[-1]['unit']
if (Path('/sys/fs/cgroup/user.slice/user-1002.slice/user@1002.service/qatlib.slice/qatlib-lean.slice')/scope).exists():
    raise ValueError('fresh scope still active')
journal=subprocess.run(['journalctl','--user','--no-pager','-u',scope,'-o','short-iso-precise','--utc'],check=True,capture_output=True).stdout
(t/'native-recordfree-fresh.journal').write_bytes(journal)
doc={k:base[k] for k in ('upstream_commit','hadamard6_commit','mathlib_commit','toolchain','qatlib_tools_version','linux_leanchecker_sha256')}
doc.update({'command':['lake','env','leanchecker','--fresh','NoFourMUBs.OQ.RecordFreeMaximum'],
 'exit_code':code,'supervisor_start_utc':utc(prefix.with_suffix('.start')),'supervisor_finish_utc':finish,
 'first_resource_sample_utc':stamp(samples[0]['utc']),'last_resource_sample_utc':stamp(samples[-1]['utc']),
 'cpu_quota':1,'memory_max_bytes':int(samples[-1]['memory.max']),
 'observed_memory_peak_bytes':max(int(s['memory.peak']) for s in samples),
 'last_sample_cpu_seconds':round(int(samples[-1]['cpu.stat'].split()[1])/1.e6,6),
 'sampled_oom_kills':max(int(s['events']['oom_kill']) for s in samples),
 'sampled_memory_max_events':max(int(s['events']['max']) for s in samples),
 'supervisor_checkpoint':json.loads(checkpoint[1])['identity'] if checkpoint else None,
 'supervisor_log_sha256':hashfile(log),'sampled_resources_sha256':hashfile(resource),'journal_sha256':sha256(journal).hexdigest(),
 'root_logic':'Conditional exact maximum for complete complex orthonormal bases in dimension six.',
 'conditional_hypotheses':'The record-free theorem takes seed and edge ball certificates, seed and edge boundary coverage, the Fourier anchor and independent Tao exclusion.',
 'native_named_build':'native-tao-verification.json',
 'native_source_statements_and_axiom_audits':'native-maxima-verification.json','logic_axioms':source['logic_axioms'],
 'original_global_fresh_receipt':'native-global-verification.json','frozen_inputs':moduli})
(out/'native-recordfree-fresh-verification.json').write_text(json.dumps(doc,indent=2)+'\n')
print(finish,code,sha256(journal).hexdigest(),journal.decode(errors='replace')[-600:])
