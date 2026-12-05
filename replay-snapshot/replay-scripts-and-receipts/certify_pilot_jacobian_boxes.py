"""Fit each of the four tighter published Jacobian boxes into the existing robust Gram criterion."""
from continue_proofs_dec03 import t,w,build
from pathlib import Path
from fractions import Fraction as F
import hashlib,json,gzip,time
p=t/'group00-geometry-qa';src=t/'pilot-gram-kernel';src.mkdir(exist_ok=True)
def put(rel,s):
 for root in (src,p):
  path=root/rel;path.parent.mkdir(parents=True,exist_ok=True)
  if path.exists():assert path.read_text()==s,path
  else:path.write_text(s)
gram=Path('QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasNormalGram.lean')
s=(w/gram).read_text()
start=s.index('/-- For every rectangular Jacobian');body=s.index('  have hinj :',start);end=s.index('\nend QatlibOpenQuestions.',body)
general="""/-- An invertible preconditioned matrix gives the rectangular Jacobian full column rank. -/
theorem gram_of_preconditioner (b : Matrix N K ℝ) (a : Matrix K N ℝ)
    (hdet : (b*a).det ≠ 0) :
    (aᵀ*a).PosDef ∧ (aᵀ*a).det ≠ 0 ∧ ((aᵀ*a)⁻¹*aᵀ)*a=1 := by
  have hunit : IsUnit (b*a) := (b*a).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
"""
proof=s[body:end].replace('(lift b).mulVec','b.mulVec')
signature=s[start:s.index(' := by\n',start)]
extra="""
/-- Rescaling the rectangular matrix and the left preconditioner reciprocally preserves the Gram conclusion. -/
theorem gram_scaled {b : Matrix N K ℚ} {m : Matrix K N ℚ} (hb : good b m) (s : ℝ)
    (a : Matrix K N ℝ) (ha : ∀ k j, |lift m k j-s*a k j| ≤ 1/256) :
    (aᵀ*a).PosDef ∧ (aᵀ*a).det ≠ 0 ∧ ((aᵀ*a)⁻¹*aᵀ)*a=1 := by
  apply gram_of_preconditioner (s • lift b)
  rw [Matrix.smul_mul, ← Matrix.mul_smul]
  exact left_mul_det_ne_zero hb (s • a) ha
"""
put(gram,s[:start]+general+proof+'\n'+signature+' :=\n  gram_of_preconditioner (lift b) a (left_mul_det_ne_zero hb a ha)\n'+extra+s[end:])
folder=Path('MUB6Joint/PilotGram')
def literal(mat):return 'Matrix.of ![\n  '+',\n  '.join('!['+', '.join(map(str,r))+']' for r in mat)+']'
while not (t/'checked-pilot-jacobian-inputs.exit').is_file():time.sleep(4)
assert (t/'checked-pilot-jacobian-inputs.exit').read_text().strip()=='0'
for n in (2346,2569,2598,2634):
 f=t/'pilot-jacobian-boxes'/(str(n)+'.json.gz');o=json.loads(gzip.decompress(f.read_bytes()));sc=o['scale'];L=o['left_ref'];A=o['jacobian_ref']
 assert sc==2**24 and len(A)==30 and len(L)==21 and all(len(row)==21 for row in A) and all(len(row)==30 for row in L)
 assert all(F(sum(map(abs,row)),8*sc)<=5 for row in L)
 assert all(sum(abs((sc*sc if i==j else 0)-sum(lk*a[j] for lk,a in zip(l,A,strict=True))) for j in range(21))*3<=sc**2 for i,l in enumerate(L))
 doc=f"""import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalGram
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.PilotGram.Seed{n}
open Matrix QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram

/-- Released physical rectangular Jacobian, rounded to the nearest multiple of 2⁻²⁴. -/
def reference : Matrix K N ℚ := fun i j => (({literal(A)} : Matrix K N ℤ) i j : ℚ) / {sc}

/-- The rounded source left preconditioner divided by eight. -/
def left : Matrix N K ℚ := fun i j => (({literal(L)} : Matrix N K ℤ) i j : ℚ) / {8*sc}

private def scaledRef : Matrix K N ℚ := fun i j => 8*reference i j

theorem good_box : good left scaledRef := by decide +kernel

/-- Every real Jacobian in this component box has a positive definite Gram and a canonical left inverse. -/
theorem enclosed_gram (a : Matrix K N ℝ) (ha : ∀ k j, |lift reference k j-a k j| ≤ 1/1048576) :
    (aᵀ*a).PosDef ∧ (aᵀ*a).det ≠ 0 ∧ ((aᵀ*a)⁻¹*aᵀ)*a=1 := by
  apply gram_scaled good_box 8
  intro k j
  have eq : lift scaledRef k j - 8*a k j = 8*(lift reference k j-a k j) := by
    change ((8*reference k j : ℚ):ℝ) - 8*a k j = 8*((reference k j:ℝ)-a k j)
    push_cast
    ring
  rw [eq, abs_mul]
  have h := ha k j
  norm_num
  linarith only [h]

#print axioms enclosed_gram
run_cmd do
  for ax in ← Lean.collectAxioms ``enclosed_gram do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end MUB6Joint.PilotGram.Seed{n}
"""
 put(folder/(f'Seed{n}.lean'),doc)
for n in (2346,2569,2598,2634):build(f'pilot-jacobian-gram-{n}',p,[f'MUB6Joint.PilotGram.Seed{n}'])
