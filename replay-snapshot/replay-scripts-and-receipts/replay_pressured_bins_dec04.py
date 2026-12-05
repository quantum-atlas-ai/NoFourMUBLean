"""Resume two genuine geometric compilations that exceeded the local 4 GiB resident set."""
import concurrent.futures, json, os, signal, sys, time
from pathlib import Path
from continue_proofs_dec03 import t, native
from types import ModuleType
helper = ModuleType("native_recovery")
exec((t/'recover_memory_bound_sc175.py').read_text().split('with concurrent.futures.ThreadPoolExecutor')[0],helper.__dict__)
entries = [
    ('shared-slab-geometry',270444,t/'sc175-native-shared-geometry',helper.shared_geometry),
    ('factored-release-physics',253705,native,helper.native_geometry),
]
def run(entry):
    key,pid,project,run_stage=entry
    proc=Path('/proc')/str(pid)
    lean=project/'kernel_atlas/lean/KernelAtlas/Bins.lean'
    argv=proc.joinpath('cmdline').read_bytes().decode().split('\0')
    assert Path(argv[0]).name=='lean' and str(lean) in argv and '-M4096' in argv
    cg=Path('/sys/fs/cgroup')/proc.joinpath('cgroup').read_text().strip().split('::')[1].lstrip('/')
    assert 'qatlib-lean-build-' in cg.name
    mem=lambda k:int((cg/k).read_text().strip())
    io={s.split(':')[0]:int(s.split(':')[1]) for s in proc.joinpath('io').read_text().splitlines()}
    events=dict(s.split() for s in (cg/'memory.events').read_text().splitlines())
    assert io['read_bytes']>20*2**30 and int(events['max'])>18000 and mem('memory.current')>.95*mem('memory.max') and mem('memory.max')==4*2**30
    proof={'pid':pid,'source':str(lean),'cgroup':cg.name,'resident_budget':mem('memory.max'),'current':mem('memory.current'),
           'read_bytes':io['read_bytes'],'memory_events':events,'next_admitted_budget_gib':10,'action':'restart this compiler at the new pool allocation'}
    (t/(key+'-resident-pressure.json')).write_text(json.dumps(proof,indent=2)+'\n')
    os.kill(pid,signal.SIGTERM)
    while not (t/(key+'.exit')).exists():time.sleep(2)
    assert (t/(key+'.exit')).read_text().strip()!='0'
    run_stage()
helper.memory_failure=lambda k: (t/(k+'-resident-pressure.json')).is_file() and (t/(k+'.exit')).is_file() and not helper.done(k)
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as p:
    for x in p.map(run,entries):pass
