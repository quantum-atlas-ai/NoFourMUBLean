module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003PhysicalJacobian
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericTangent
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed3.TangentPhysicalBridge
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0003 Orientation NormalGram ExactCenterGram NormalGram.Seed0
open ForcedCompletion.Seed3 (actualH all_entries)
open ExactCenterGram.Seed3.JacobianMass (physical_box true_inverse_norm)

theorem physical_left (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    canonicalLeft (normalJac (actualH h v))*normalJac (actualH h v) = 1 := by
  have b := physical_box _ (all_entries h v hh hv)
  exact (NormalGram.Seed3.enclosed_gram _ (fun i j => (b i j).trans (by norm_num))).2.2

theorem physical_inverse_norm (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (x : K→ℝ) :
    length (canonicalLeft (normalJac (actualH h v))*ᵥx) ≤ (141/100:ℝ)*length x := by
  have b := true_inverse_norm _ (all_entries h v hh hv) x
  simpa only [Rat.cast_div,Rat.cast_ofNat] using b

#print axioms physical_left
#print axioms physical_inverse_norm
run_cmd do
  for decl in [``physical_left,``physical_inverse_norm] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed3.TangentPhysicalBridge
