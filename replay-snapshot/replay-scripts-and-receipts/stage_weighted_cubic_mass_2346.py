"""Emit small exact mass checks for the original Cap001 weighted cubic tensor."""

from fractions import Fraction
import re
from continue_proofs_dec03 import t
from stage_group00_core_frobenius_mass import array
from stage_factored_mixed_2346 import frozen_columns

work=t/'group00-geometry-qa'
pilot=work/'MUB6Joint/PilotBox'
target=pilot/'Cap2346CubicMass'
target.mkdir(exist_ok=True)

physical=(pilot/'ProjectedCubic2346.lean').read_text()
_, mid=array(physical,'midpoint')
_, width=array(physical,'width')
a=(pilot/'Cap2346Output.lean').read_text()
data=a.split('def normalData : Matrix (Fin 4) (Fin 21) ℤ :=',1)[1].split('/--',1)[0]
left=[[int(k) for k in re.findall(r'-?\d+',row)] for row in re.findall(r'!\[(-?\d[^\]\n]+)\]',data)]
dx,_=frozen_columns()
phase_scale=int(re.search(r'^def phaseScale : ℤ := (\d+)$',a,re.M)[1])
scales=list(map(int,re.findall(r'^def (?:scale|widthScale) : ℤ := (\d+)$',physical,re.M)))
assert scales[0]==scales[1]
assert len(left)==4 and all(len(row)==21 for row in left)
masses=[]
for row in left:
    terms=[]
    for j in range(64):
        center=sum(x*mid[i][j] for i,x in enumerate(row))
        outward=sum(abs(x)*width[i][j] for i,x in enumerate(row))
        terms.append((abs(center)+outward)**2)
    masses.append([sum(terms[j:j+8]) for j in range(0,64,8)])
assert Fraction(sum(map(sum,masses)),(dx*phase_scale*scales[0])**2)<=13806**2
vec='!['+',\n  '.join('!['+', '.join(map(str,row))+']' for row in masses)+']'

head='''set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346CubicMass
'''
module='MUB6Joint.PilotBox.Cap2346CubicMass'
end=f'end {module}\n'
data_source='''import MUB6Joint.PilotBox.Cap2346Output
import MUB6Joint.PilotBox.ProjectedCubic2346
import MUB6Joint.PilotBox.WeightedBox
import MUB6Joint.PilotBox.MixedTensor
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

'''+head+'''open Cap2346Output (normalData phaseScale)
open ProjectedCubic2346 (midpoint width scale widthScale)
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (xscale)

/-- The outward absolute entry of the weighted cubic interval at its exact scale. -/
def weighted_entry (i : Fin 4) (j : Fin 64) : ℤ :=
  TangentArithmetic.absInt ((normalData * midpoint) i j) + WeightedBox.widths normalData width i j

/-- A small sum of squared entries of the actual weighted cubic matrix. -/
def block_mass (i : Fin 4) (b : Fin 8) : ℤ :=
  ∑ j : Fin 8, (weighted_entry i (MixedTensor.order 8 8 (b,j)))^2

/-- Expected integer masses in the original row and column order. -/
def exact_mass : Fin 4 → Fin 8 → ℤ := '''+vec+'\n\n'+end
(target/'Data.lean').write_text(data_source)
for i in range(4):
    body=f'''import {module}.Data

{head}
/-- Check the eight small sums in normalized target coordinate {i}. -/
theorem row{i} (b : Fin 8) : block_mass {i} b = exact_mass {i} b := by
  fin_cases b <;> decide +kernel

#print axioms row{i}

{end}'''
    (target/f'Row{i}.lean').write_text(body)

complete=''.join(f'import {module}.Row{i}\n' for i in range(4))+'\n'+head+'''open Cap2346Output (normalData phaseScale)
open ProjectedCubic2346 (midpoint width scale widthScale)
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (xscale)

private theorem block_exact (i : Fin 4) (b : Fin 8) : block_mass i b = exact_mass i b := by
  fin_cases i
  · exact row0 b
  · exact row1 b
  · exact row2 b
  · exact row3 b

/-- The summed actual weighted intervals fit the original cubic derivative allowance. -/
theorem mass_le :
    ((∑ i, ∑ j, (weighted_entry i j)^2 : ℤ) : ℚ) /
      ((phaseScale * xscale * scale : ℤ) : ℚ)^2 ≤ (13806 : ℚ)^2 := by
  have split (i : Fin 4) : (∑ j, (weighted_entry i j)^2) = ∑ b, exact_mass i b := by
    rw [← (MixedTensor.order 8 8).sum_comp (fun j => (weighted_entry i j)^2), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ => block_exact i b
  simp_rw [split]
  decide +kernel

#print axioms mass_le
run_cmd do
  for ax in ← Lean.collectAxioms ``mass_le do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

'''+end
(pilot/'Cap2346CubicMass.lean').write_text(complete)
print('Weighted cubic replay uses four rows of eight exact column masses.')
