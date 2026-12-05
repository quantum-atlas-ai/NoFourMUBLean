import MUB6Joint.PilotBox.PublishedCenters.Seed2728
import MUB6Joint.PilotBox.TangentControl2728
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2728

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center PublishedFlat.Physical Trig.Record2728
open PhysicalNormalMap (Parameters)

private abbrev inv := TangentArithmetic.Seed2728.inverse
private abbrev u := Group12.seed2728.frame
private abbrev m := TangentArithmetic.Seed2728.frameCorners

/-- The left-inverse defect and projected tangent residual at the same completed
matrix defined by the original left and right side balls. -/
theorem center_gram_linear (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε) :
    let H := whole (rationalPoint horizontalTheta) h v
    let B := Matrix.toEuclideanLin (TangentDefect.leftMatrix inv)
    let A := Matrix.toEuclideanLin (TangentDefect.physicalNormal H)
    let T := Matrix.toEuclideanLin (Matrix.of (TangentIntervals.derivative H
      (TangentArithmetic.corrected u m) (TangentArithmetic.correctedScale u)))
    (∀ x : EuclideanSpace ℝ (Fin 21), ‖x - B (A x)‖ ≤ ‖x‖ / 2048) ∧
    (∀ p : Parameters, ‖B (T p)‖ ≤ (1/65536 : ℝ) * ‖p‖) := by
  dsimp only
  let H := whole (rationalPoint horizontalTheta) h v
  have inside := physical h v hh hv
  refine ⟨TangentArithmetic.Seed2728.physical_defect H inside, ?_⟩
  intro p
  refine (TangentControl2728.projection _).trans ?_
  refine (mul_le_mul_of_nonneg_left (TangentControl2728.tangent_residual H inside p)
    (by norm_num : (0 : ℝ) ≤ 23)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg p)

#print axioms center_gram_linear
run_cmd do
  for ax in ← Lean.collectAxioms ``center_gram_linear do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PublishedCenters.Seed2728
