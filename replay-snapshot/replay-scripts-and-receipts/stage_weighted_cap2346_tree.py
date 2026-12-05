"""Attach the original Cap001 weighted cubic subdivision to Lean's integer checker."""
from functools import cache
from hashlib import sha256
import json
from pathlib import Path

from continue_proofs_dec03 import t

receipt = t/'group00-cap001-2346-original-weighted-cubic.json'
plan = json.loads(receipt.read_bytes())
binary = receipt.with_suffix('.bin').read_bytes()
assert len(binary) == plan['tree_nodes'] == 1621
assert sha256(binary).hexdigest() == plan['tree_sha256']
assert (plan['source'],plan['cap'],plan['target']) == (2346,1,2711)
out=t/'group00-geometry-qa/MUB6Joint/PilotBox/Cap2346CubicCap'
out.mkdir(exist_ok=True)
module='MUB6Joint.PilotBox.Cap2346CubicCap'
header=f'''set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace {module}
open CapBoxRange CapBoxTree
'''
footer=f'end {module}\n'
scale=plan['direction_scale']


def vec(items):
    return '!['+', '.join(items)+']'


def box_lean(box):
    return vec(f'⟨{lo},{hi}⟩' for lo,hi in box)


@cache
def end_of(at):
    return at+1 if binary[at]<3 else end_of(end_of(at+1))


def tree(at):
    code=binary[at]
    if code<3:
        return f'.leaf {code}'
    return f'.branch {code-3} ({tree(at+1)}) ({tree(end_of(at+1))})'


def stage():
    value=plan['height'].split('/')
    coefficients=vec(box_lean(row) for row in plan['coefficient_intervals'])
    data='import MUB6Joint.PilotBox.CapBoxCubic\n\n'+header+f'''
/-- Exact scaled coefficient intervals computed from the published weighted cubic tensor. -/
def coefficients : Fin 4 → Fin 20 → Range := {coefficients}

/-- Replay the original direction sphere, cap and weighted cubic norm tests. -/
def cubicTest : Fin 3 → Box → Bool :=
  CapBoxCubic.tests {scale} {vec(map(str,plan['normal']))} {value[0]} {value[1]}
    ({plan['norm_limit']}^2 * ({scale} : ℤ)^8) coefficients

'''+footer
    (out/'Data.lean').write_text(data)
    chunks=[]
    closed=[]
    def visit(at,box):
        active = end_of(at)-at
        if active <= 190:
            idx=len(chunks)
            name=f'Part{idx:02}'
            chunks.append(name)
            (out/(name+'.lean')).write_text(f'import {module}.Data\n\n'+header+f'''
/-- The exact subdivision below published direction-box node {at}. -/
def tree{idx:02} : Tree := {tree(at)}

/-- All terminal tests in this closed box succeed in exact arithmetic. -/
theorem pass{idx:02} : check cubicTest ({box_lean(box)} : Box) tree{idx:02} = true := by
  decide +kernel

#print axioms pass{idx:02}

'''+footer)
            return f'tree{idx:02}', f'pass{idx:02}'
        j=binary[at]-3
        lo,hi=box[j]
        mid=(lo+hi)//2
        lower=box[:j]+((lo,mid),)+box[j+1:]
        upper=box[:j]+((mid,hi),)+box[j+1:]
        left, hl=visit(at+1,lower)
        right, hr=visit(end_of(at+1),upper)
        closed.append(f'''
/-- Read both children of the cap subdivision at node {at}. -/
def node{at} : Tree := .branch {j} {left} {right}

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode{at} : check cubicTest ({box_lean(box)} : Box) node{at} = true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨{hl}, {hr}⟩
''')
        return f'node{at}', f'passNode{at}'
    root=(((-scale,scale)),)*4
    assert end_of(0)==len(binary)
    name,accept=visit(0,root)
    text=''.join(f'import {module}.{part}\n' for part in chunks)+'import Lean.Util.CollectAxioms\n\n'+header
    text+=''.join(closed)+f'''
/-- The complete source-cube subdivision from the exact weighted cubic replay. -/
def subdivision : Tree := {name}

/-- The weighted cubic subdivision succeeds on all four original direction coordinates. -/
theorem checked : check cubicTest ({box_lean(root)} : Box) subdivision = true :=
  {accept}

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

'''+footer
    (out/'Complete.lean').write_text(text)
    print(len(chunks),'Lean proof shards')

if __name__=='__main__':
    stage()
