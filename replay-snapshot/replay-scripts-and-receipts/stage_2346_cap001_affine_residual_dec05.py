"""Translate the exact cap subdivision into independently checked Lean subtrees."""
from fractions import Fraction
from functools import cache
from hashlib import sha256
from pathlib import Path
import json

from check_cap001_quadratic_boxes import SCALE

run = Path(__file__).resolve().parent
out = run/'group00-geometry-qa/MUB6Joint/PilotBox/Cap2346AffineResidual'
out.mkdir(exist_ok=True)
data = json.loads((run/'group00-cap001-2346-original-affine-residual-pinned.json').read_bytes())
raw = (run/'group00-cap001-2346-original-affine-residual-pinned-tree.bin').read_bytes()
assert sha256(raw).hexdigest()==data['tree_sha256'] and len(raw)==data['length']
module = 'MUB6Joint.PilotBox.Cap2346AffineResidual'
basic = 'import MUB6Joint.PilotBox.CapBoxQuadratic'
head = '''set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic
'''
end = 'end MUB6Joint.PilotBox.Cap2346AffineResidual'

def vec(values):
    return '!['+', '.join(values)+']'

def rvalue(bounds):
    return '⟨'+', '.join(map(str,bounds))+'⟩'

def tests_data():
    origin = vec(map(rvalue,data['origin']))
    linear = vec(vec(map(rvalue,row[:4])) for row in data['coefficients'])
    quadratic = vec(vec(map(rvalue,row[4:])) for row in data['coefficients'])
    normal = vec(map(str,data['normal']))
    hn,hd = data['height'].split('/')
    squared_bound = Fraction(data['norm_limit_squared'])
    scaled_limit = squared_bound * SCALE**6
    limit = scaled_limit.numerator // scaled_limit.denominator
    return f'''{basic}
import Mathlib.LinearAlgebra.Matrix.Notation
import Lean.Util.CollectAxioms

{head}
/-- Exact dyadic coefficient envelopes of the published target predictor. -/
def capFit : Fit := ⟨{SCALE}, {origin}, {linear}, {quadratic}⟩

/-- Test the original source cap and the predictor norm budget at every leaf. -/
def capTest : Fin 3 → Box → Bool :=
  tests capFit {normal} {hn} {hd} {limit}

{end}
'''

@cache
def past(at):
    code=raw[at]
    return at+1 if code<3 else past(past(at+1))

def term(at):
    code = raw[at]
    if code<3:
        return f'.leaf {code}'
    return f'.branch {code-3} ({term(at+1)}) ({term(past(at+1))})'

def child_boxes(b, i):
    a,z = b[i]
    c = (a+z)//2
    return (b[:i]+((a,c),)+b[i+1:],b[:i]+((c,z),)+b[i+1:])

def make_chunk(at,box,index):
    cut = vec(map(rvalue,box))
    key = f'Chunk{index:03}'
    title = f'''/-- Closed input box at subdivision node {at}. -/
def box{index:03} : Box := {cut}

/-- Exact branch instructions at subdivision node {at}. -/
def tree{index:03} : Tree :=
  {term(at)}

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check{index:03} : check capTest box{index:03} tree{index:03} = true := by
  decide +kernel

#print axioms check{index:03}
'''
    body = f'import {module}.Data\n\n{head}\n{title}\n{end}\n'
    (out/(key+'.lean')).write_text(body)
    return f'tree{index:03}',key

def decompose(min_size):
    chunks, glue = [], []
    root = ((-SCALE,SCALE),)*4
    def visit(at,box):
        size=past(at)-at
        if size<=min_size:
            j = len(chunks)
            name,key=make_chunk(at,box,j)
            chunks.append(key)
            return name, f'check{j:03}'
        pos=raw[at]-3
        left,right=child_boxes(box,pos)
        tl,hl=visit(at+1,left)
        tr,hr=visit(past(at+1),right)
        name, proof = f'treeNode{at}', f'checkNode{at}'
        b = vec(map(rvalue,box))
        glue.append(f'''/-- Join verified children at subdivision node {at}. -/
def {name} : Tree := .branch {pos} {tl} {tr}

/-- Replay both closed child checks at subdivision node {at}. -/
theorem {proof} : check capTest ({b} : Box) {name} = true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨{hl}, {hr}⟩
''')
        return name,proof
    all_tree,all_check=visit(0,root)
    imports=''.join(f'import {module}.{chunk}\n' for chunk in chunks)
    body=f'{imports}\n{head}\n'+'\n'.join(glue)+f'''
/-- The full exact predictor subdivision. -/
def originalCapTree : Tree := {all_tree}

/-- The full source direction cube is covered by the checked residual subdivision. -/
theorem originalCapCheck : check capTest ({vec(map(rvalue,root))} : Box) originalCapTree = true :=
  {all_check}

#print axioms originalCapCheck
run_cmd do
  for ax in ← Lean.collectAxioms ``originalCapCheck do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

{end}
'''
    (out/'Complete.lean').write_text(body)
    return len(chunks)

assert past(0)==len(raw)
(out/'Data.lean').write_text(tests_data())
count=decompose(1250)
print(count, len(raw))
