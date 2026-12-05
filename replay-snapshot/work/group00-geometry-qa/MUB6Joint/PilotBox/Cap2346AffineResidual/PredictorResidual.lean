import MUB6Joint.PilotBox.Cap2346AffineResidual.PhysicalPrediction
import MUB6Joint.PilotBox.Cap2346AffineResidual.RealBound
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346 (caps)

/-- At the actual seed-2346 radius, the physical predictor differs from the
published affine predictor by at most the certified normalized Euclidean budget. -/
theorem residual_at_cap (w : Fin 4 → ℝ) (sphere : ∑ j, (w j)^2 = sourceRadius^2)
    (hit : (caps 1).Hits sourceRadius w) :
    (∑ j, ((quadraticPrediction w - affine sourceRadius w) j)^2) ≤ (3/50 : ℝ)^2 := by
  simp_rw [predictor_diff]
  exact on_published_cap constantShift tangentShift quadraticCoeff
    physical_const physical_linear physical_quad radius_pos w sphere hit

#print axioms residual_at_cap
run_cmd do
  for ax in ← Lean.collectAxioms ``residual_at_cap do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
