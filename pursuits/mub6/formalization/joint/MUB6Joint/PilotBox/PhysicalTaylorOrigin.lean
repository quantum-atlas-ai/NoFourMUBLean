import QatlibOpenQuestions.OpenQuestions.MUB6.FourierPilotPhysicalCenters
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedChart
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectNormalDerivative
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.PhysicalTaylorOrigin
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation (Phase phaseMatrix6)
open MatchedChart (Weights Directions4 Hessian4 projectionWith)
open ProjectedGram (centerWeights)
open PhysicalNormalMap (Parameters equation raw gramRow coordinates shift velocity acceleration)
open ProjectedPredictor (Normal)
open PublishedProjection (rawSlopes rawCurvatures rawNormals frozen_weights)
open DirectDifference (centerProducts)
open NormalBasis (horizontal normalColumn)
open StoredJacobian (P rows different_rows)

/-- The dephased center weights are exactly the physical complex products used by the interval matrix. -/
theorem weights (H : Matrix (Fin 6) (Fin 6) ℂ) (q : Phase)
    (base : H = phaseMatrix6 q) (first : ∀ i, H i 0=1) :
    centerWeights (horizontal q) = centerProducts H := by
  funext i k
  exact frozen_weights q H base first i k

/-- Unit-modulus entries give the coefficient bound for the derivatives of the actual chart. -/
theorem unit_le (H : Matrix (Fin 6) (Fin 6) ℂ) (q : Phase)
    (base : H = phaseMatrix6 q) (first : ∀ i, H i 0=1) (unit : ∀ i k, ‖H i k‖ = 1)
    (i : P) (k : Fin 6) : ‖centerWeights (horizontal q) i k‖ ≤ 1 := by
  rw [weights H q base first]
  change ‖H (rows i).1 k * star (H (rows i).2 k)‖ ≤ 1
  rw [norm_mul, norm_star, unit, unit, one_mul]

/-- The constant coefficient of the direct projected Gram residual vanishes at the actual Hadamard center. -/
theorem residual_zero (H : Matrix (Fin 6) (Fin 6) ℂ) (q : Phase)
    (base : H = phaseMatrix6 q) (first : ∀ i, H i 0=1) (gram : H*Hᴴ = (6:ℂ) • 1)
    (w : Weights) (u : Directions4) (h : Hessian4) :
    projectionWith .direct w (horizontal q) u h (0,0) = 0 := by
  change equation w (centerWeights (horizontal q)) (rawSlopes u) (rawCurvatures h) (rawNormals normalColumn)
    ((0 : Parameters),(0 : Normal)) = 0
  have each (i : P) : gramRow (centerWeights (horizontal q)) (rawSlopes u) (rawCurvatures h)
      (rawNormals normalColumn) (coordinates (0,0)) i = 0 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M (rows i).1 (rows i).2) gram
    have sum_zero : ∑ k, centerProducts H i k = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, different_rows i, centerProducts] using e
    simpa [gramRow, shift, velocity, acceleration, coordinates, weights H q base first] using sum_zero
  have zero : raw w (centerWeights (horizontal q)) (rawSlopes u) (rawCurvatures h)
      (rawNormals normalColumn) (coordinates (0,0)) = 0 := by
    funext i
    simp [raw, each]
  simp [equation, zero]

#print axioms weights
#print axioms unit_le
#print axioms residual_zero
run_cmd do
  for decl in [``weights,``unit_le,``residual_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PhysicalTaylorOrigin
