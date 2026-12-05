"""Replay the original rational formulas with certified norm_num arithmetic, one chart per module."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

w,t,e=map(Path,sys.argv[1:4])
p=t/'group00-geometry-qa'
dst=t/'group00-budget-split'
mixed=Path('MUB6Joint/Mixed')
ns='MUB6Joint.MixedFourier.Group00Scalars'
inputs=(t/'group00-c1-scalars/Group00Scalars.lean').read_text()
base=inputs[:inputs.index('/-- Original')].replace('import Lean.Util.CollectAxioms','import Mathlib.Tactic.NormNum\nimport Lean.Util.CollectAxioms')
rows=[2346,2569,2598,2634]
for i in rows:
    start=inputs.index('/-- Original upper dyadics of the whole-ball correction for released seed '+str(i))
    part=inputs[start:inputs.index(':= by decide +kernel',start)]
    proof=[':= by',f'  refine ⟨?_, rfl, rfl⟩','  rw [Bounds.passes, decide_eq_true_eq]','  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩',
           f'  all_goals norm_num [Bounds.rate, Bounds.base, Bounds.residual, Bounds.error, Bounds.direct, bound{i}]','',f'#print axioms checked{i}',f'end {ns}','']
    src=dst/mixed/'WholeBallBudgets'/f'Seed{i}.lean'
    src.parent.mkdir(parents=True,exist_ok=True)
    src.write_text(base+part+'\n'.join(proof))
audit=inputs[inputs.index('run_cmd do'):]
(dst/mixed/'Group00Scalars.lean').write_text('\n'.join(f'import MUB6Joint.Mixed.WholeBallBudgets.Seed{i}' for i in rows)+'\nimport Lean.Util.CollectAxioms\n\nnamespace '+ns+'\n'+audit)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
while not (t/'pilot-c1-and-caps.exit').exists():time.sleep(10)
if (t/'pilot-c1-and-caps.exit').read_text().strip()=='0':sys.exit(0)
manifest=p/'lake-manifest.json'
m=json.loads(manifest.read_bytes());math=next(v for v in m['packages'] if v['name']=='mathlib')
rev='56a005855ea17e0b0958f73ec801ae140b0a1679'
assert math['rev']==rev and subprocess.check_output(['git','-C',p/'.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip()==rev
math['inputRev']=rev
manifest.write_text(json.dumps(m,indent=2)+'\n')
for f in dst.rglob('*.lean'):
    dest=p/f.relative_to(dst);dest.parent.mkdir(parents=True,exist_ok=True)
    if dest.exists() and dest.read_bytes()!=f.read_bytes():assert dest.name=='Group00Scalars.lean' and dest.read_text()==inputs
    dest.write_bytes(f.read_bytes())
resource=['--no-prepare','--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800']
name='pilot-c1-caps-repaired'
with (t/(name+'.log')).open('w') as f:
    rc=subprocess.call([e,'run',*resource,'--','lake','build','MUB6Joint.Mixed.Group00Caps','MUB6Joint.Mixed.Group00Scalars'],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
(t/(name+'.exit')).write_text(str(rc)+'\n');sys.exit(rc)
