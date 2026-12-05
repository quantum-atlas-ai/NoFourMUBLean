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
prefix=t/'native-recordfree-retry'
log=prefix.with_suffix('.log')
code=int(prefix.with_suffix('.exit').read_text())
finish=utc(prefix.with_suffix('.finish'))
resource=t/'native-recordfree-retry-resource.jsonl'
samples=[json.loads(l) for l in resource.read_text().splitlines()]
base=json.loads((out/'native-global-verification.json').read_text())
source=json.loads((out/'native-maxima-verification.json').read_text())
stage=Path((t/'native-recordfree-retry.target').read_text().strip())
project=stage/'no-four'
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
(t/'native-recordfree-retry.journal').write_bytes(journal)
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
doc.update({'status':'accepted' if code==0 else 'not_accepted',
 'cpu_max':'100000 100000','stage_timeout_seconds':43200,'module_timeout_seconds':43200,
 'prior_attempt':'native-recordfree-fresh-verification.json',
 'copied_project_device':'/dev/sda6','copied_project_filesystem':'ext4',
 'staging_supervisor_log_sha256':hashfile(t/'native-recordfree-stage.log'),
 'all_mapped_copy_manifest_sha256':hashfile(stage/'mapped-manifest.sha256'),
 'git_pins_and_root_trees':json.loads((stage/'verified-git-roots.json').read_text()),
 'cross_disk_file_count':52651,'cross_disk_file_bytes':8043800491})
maps=json.loads((t/'native-recordfree-retry-maps.json').read_text())
if maps['sampled_original_logic_mappings_outside_staged_disk']:
    raise ValueError('found non-staged logical inputs')
extra={}
for rel in maps['additional_staged_files_beyond_first_snapshot']:
    a,b=hashfile(t/rel),hashfile(stage/rel)
    if a!=b: raise ValueError('extra mapped input differs: '+rel)
    extra[rel]=a
doc['additional_checked_mappings']=extra
doc['sampled_original_logic_mappings_outside_staged_disk']=[]
jr=journal.decode()
m=re.search(r'Consumed (?:(\d+)h )?(?:(\d+)min )?([\d.]+)s CPU time',jr)
if m:
    doc['systemd_cpu_seconds']=3600*int(m[1] or 0)+60*int(m[2] or 0)+float(m[3])

(out/'native-recordfree-fresh-retry-verification.json').write_text(json.dumps(doc,indent=2)+'\n')
print(finish,code,sha256(journal).hexdigest(),journal.decode(errors='replace')[-600:])
