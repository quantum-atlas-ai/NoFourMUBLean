module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoPhysicalInverse
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoReferenceLowerDefect
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed2
open QatlibOpenQuestions.MUB6.SeedSide
open Orientation Center Trig.Record0002 NormalGram NormalBasis StoredJacobian
open ForcedCompletion.Seed2 (actualH all_entries)
theorem physical_inverse_norm_strong (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (y : K→ℝ) :
    NormalGram.Seed0.length (NormalGram.Seed0.canonicalLeft (normalJac (actualH h v))*ᵥy) ≤
      (7/5)*NormalGram.Seed0.length y := by
  let a := normalJac (actualH h v)
  have box := in_source_jacobian_box _ (all_entries h v hh hv)
  have unit : IsUnit (aᵀ*a).det := isUnit_iff_ne_zero.mpr
    (NormalGram.Seed2.enclosed_gram _ (fun i j => (box i j).trans (by norm_num))).2.1
  exact NormalGram.GenericLowerDefect.inverse_bound_of_expands (lift NormalGram.Seed2.reference)
    a (77/100) (1/512) (7/5) (by norm_num) (by norm_num) NormalGram.Seed2.reference_expands box unit (by norm_num) y


#print axioms physical_inverse_norm_strong
run_cmd do
  for a in ← Lean.collectAxioms ``physical_inverse_norm_strong do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed2
