"""Check the per-seed projection caps needed beyond the common norm sixteen estimate."""
import gzip
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

from continue_proofs_dec03 import build, t

project=t/'group00-geometry-qa'
out=project/'MUB6Joint/PilotBox/PublishedInverses'
out.mkdir(parents=True, exist_ok=True)
prefix='MUB6Joint.PilotBox.PublishedInverses'
pursuit=t.parent/'mub6-fourier-sc175-20261204/pursuits/mub6'
receipt=json.loads(gzip.decompress((pursuit/'notes/fourier-97-physical-tangent-inputs.json.gz').read_bytes()))


def inverse_block(index,row):
    matrix=row['left_inverse_numerators']
    denominator=row['left_inverse_denominator']
    assert len(matrix)==21 and all(len(x)==30 for x in matrix)
    assert denominator==2**16
    square=Fraction(row['inverse_squared'])
    assert square==Fraction(sum(x*x for a in matrix for x in a),denominator**2)
    low=isqrt(square.numerator//square.denominator)
    cap=low if square==low**2 else low+1
    assert (cap-1)**2<square<=cap**2
    assert Fraction(row['identity_defect_squared'])<=Fraction(1,2048)**2
    data=',\n    '.join('!['+', '.join(map(str,x))+']' for x in matrix)
    return f"""
/-- The candidate dyadic projection numerator for original seed {index}. -/
def inverse{index} : Inverse := Matrix.of ![
    {data}]

/-- The original seed {index} uses a certified projection cap of {cap}. -/
theorem projection{index} (x : EuclideanSpace ℝ (Fin 30)) :
    ‖Matrix.toEuclideanLin (TangentDefect.leftMatrix inverse{index}) x‖ ≤ {cap} * ‖x‖ :=
  TangentProjectionCap.norm_le inverse{index} {cap} (by decide +kernel) x

#print axioms projection{index}
"""


items=[(int(i),v) for i,v in receipt['seeds'].items() if Fraction(v['inverse_spectral_upper'])>16]
assert len(items)==24
mods=[]
for pos in range(0,len(items),4):
    batch=items[pos:pos+4]
    group=f'Batch{pos//4:02}'
    module=f'{prefix}.{group}'
    text=f"""import MUB6Joint.PilotBox.TangentProjectionCap
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace {module}
open TangentArithmetic
"""
    text+=''.join(inverse_block(i,v) for i,v in batch)
    names=', '.join('``projection'+str(i) for i,_ in batch)
    text+=f"""
run_cmd do
  for n in #[{names}] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end {module}
"""
    path=out/f'{group}.lean'
    if not path.exists() or path.read_text()!=text:
        path.write_text(text)
    mods.append(module)
    print(module,[i for i,_ in batch],flush=True)
build('fourier-original-projection-caps-first-four-above16',project,mods[:1],4)
build('fourier-original-projection-caps-all-24-above16',project,mods[1:],4)
