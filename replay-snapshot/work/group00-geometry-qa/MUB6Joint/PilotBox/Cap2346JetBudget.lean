import MUB6Joint.PilotBox.Cap2346WeightedJets
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace MUB6Joint.PilotBox.Cap2346JetBudget
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Cap2346Output (normal_output)
open Cap2346WeightedJets (leftProjection third_bound)
open CornerOutputMatrix (action)
open GramContinuation (Phase CM gram)
open MatchedChart (Directions4 Hessian4 chart)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal)
open WeightedNormal (normal_jet)

private def r : ℚ := Group00.seed2346.radius
private def u : ℚ := 1 + 1/10^8
private def x : ℚ := 1 + 1/10^10
private def b : ℚ := x * (990943/65536)
private def speed : ℚ := u + b*r
private def distance : ℚ := u*r + b*r^2/2

/-- All-direction tensor bounds and the published radius fit the rounded jet allowances. -/
theorem scalar_bounds :
    (1563*(r/65536 + 3*r^2/(2*65536)) + 17172*r^3/6 + 16434*r^4/24 +
        677*(70*speed^3*b + 10*speed^5 + 75*b^2*speed)*r^5/120 ≤ 3/125) ∧
    (1563/2048 + 1180*r + 9890*r^2/2 + 677*x*(7*speed^3 + 15*speed*b)*r^3/6 ≤ 533/20) ∧
    (2200 + 5*677*x^2*distance ≤ 2278) ∧ 5*677*x^3 ≤ 3386 := by
  decide +kernel

/-- The corrected all-direction jet budgets fit the original target's correction allowance. -/
theorem correction_bound (q : Phase) (u₀ : Directions4) (b₀ : Hessian4)
    (p : Parameters) (z : Normal) (small : ‖z‖ ≤ (59/50000 : ℝ))
    (gram_eq : gram (chart q u₀ b₀ p z) = (6 : ℂ) • (1 : CM))
    (h0 : ‖normal_jet (action normal_output) leftProjection q u₀ b₀ p z 0 0‖ ≤ (3/125 : ℝ))
    (h1 : ‖action normal_output z -
      normal_jet (action normal_output) leftProjection q u₀ b₀ p z 1 0‖ ≤
        (533/20 : ℝ) * (59/50000))
    (h2 : ‖normal_jet (action normal_output) leftProjection q u₀ b₀ p z 2 0‖ ≤
        (2278 : ℝ) * (59/50000)^2) :
    ‖action normal_output z‖ ≤ (21387701556647/375000000000000 : ℝ) := by
  have bound := WeightedNormal.from_normal_jets (action normal_output) leftProjection q u₀ b₀ p z
    gram_eq (59/50000) (3/125) (533/20) 2278 3386 h0 h1 h2
    (fun t _ => third_bound q u₀ b₀ p z t (59/50000) small)
  exact bound.trans_eq (by norm_num)

/-- The certified predictor and center budgets leave a strict margin at the target. -/
theorem margin :
    (15/16 : ℚ) + 1913/480000 + 21387701556647/375000000000000 < 1 - 1/1000 := by
  decide +kernel

#print axioms scalar_bounds
#print axioms correction_bound
#print axioms margin
run_cmd do
  for decl in #[``scalar_bounds, ``correction_bound, ``margin] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346JetBudget
