"""Generate exact small-domain centers; no numerical output is trusted as a proof."""
from pathlib import Path
import json,hashlib
W=Path('/home/timidly/.qatlas-lean-lib/tmp/pursue-mub6-581-local')
p=W/'Sun2610-12180v1/replay-complete-20261010/full/independent_roots.jsonl'
rows=[json.loads(s) for s in p.read_text().splitlines()]
small={r['label']:r for r in rows if r['size']=='small'}
assert set(small)==set(range(48))
Q=2**44; radius=(Q+999)//1000; centers=[]
for a in range(48):
 row=[]
 for lo,hi in small[a]['domain']:
  assert (lo+hi)%2==0 and hi-lo==2*radius
  row.append((lo+hi)//2)
 centers.append(row)
lines=['import Mathlib.Data.Matrix.Notation','import Mathlib.Data.Rat.Defs','',
 '/-! Exact centers extracted from the actual completed A119 replay.',
 'Root JSON SHA256: '+hashlib.sha256(p.read_bytes()).hexdigest(),
 'Closed domains have common radius ceil(2^44/1000)/2^44. -/',
 'namespace QuantumAlgorithm.MUB6Phase.Exact','',
 f'def grid : ℚ := {Q}',f'def smallRadius : ℚ := {radius} / grid','',
 'def centerNumerator : Fin 48 → Fin 5 → ℤ := !![']
lines += ['  '+','.join(map(str,row))+(';' if a<47 else ']') for a,row in enumerate(centers)]
lines+=['','def center (a : Fin 48) (j : Fin 5) : ℚ := (centerNumerator a j : ℚ) / grid','',
 'end QuantumAlgorithm.MUB6Phase.Exact','']
out=W/'DirectCentersProbe.lean'
with out.open('x') as f:f.write('\n'.join(lines))
print('EXACT_CENTERS',len(centers),'RADIUS_NUMERATOR',radius,'FILE',out)
