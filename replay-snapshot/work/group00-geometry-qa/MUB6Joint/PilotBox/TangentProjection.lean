import MUB6Joint.PilotBox.TangentMatrixBounds
import MUB6Joint.PilotBox.TangentError
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedPhaseError
import Mathlib.Tactic.Abel
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TangentProjection
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open StoredJacobian (rows rowIndex)
open ExactCenterGram (weighted)
open NormalBasis (Phase normalCombination normalColumn frame frame_int frameBound xnum expanded xscale)
open SourceChartCoordinates (SeedMatrix TangentNormal tangentColumn)
open MatchedPhaseError (flatten normal_bound)
open TangentDefect (physicalNormal leftMatrix)

abbrev GramTarget := EuclideanSpace ℝ (Fin 30)
abbrev NormalTarget := EuclideanSpace ℝ (Fin 21)

/-- The linear part of the row Gram equations at the physical center. -/
noncomputable def phaseDerivative (h : Matrix (Fin 6) (Fin 6) ℂ) : Phase →ₗ[ℝ] GramTarget :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 30 => ℝ)).symm.toLinearEquiv.toLinearMap).comp
    { toFun := fun q p => ∑ k, (q (rows (rowIndex p)).1 k - q (rows (rowIndex p)).2 k) *
        weighted h p k
      map_add' := by
        intro a b
        funext p
        simp only [Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      map_smul' := by
        intro a b
        funext p
        simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply]
        apply Finset.sum_congr rfl
        intro k _
        ring }

theorem derivative_scaled (h : Matrix (Fin 6) (Fin 6) ℂ) (x : TangentArithmetic.Grid 4)
    (den : ℤ) (k : Fin 4) (p : Fin 30) :
    phaseDerivative h (TangentCoordinates.ofScaled x den k) p =
      TangentIntervals.derivative h x den p k := by
  change (∑ i, (TangentCoordinates.ofScaled x den k (rows (rowIndex p)).1 i -
    TangentCoordinates.ofScaled x den k (rows (rowIndex p)).2 i) * weighted h p i) = _
  simp only [TangentCoordinates.ofScaled, TangentIntervals.derivative, TangentArithmetic.rowDifference,
    Int.cast_sub, sub_div]

private theorem derivative_column (h : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 21) (p : Fin 30) :
    phaseDerivative h (normalColumn j) p = physicalNormal h p j := by
  have hcol (i k : Fin 6) : normalColumn j i k = (expanded i k j : ℝ) / (xscale : ℝ) :=
    frame_int (i,k) j
  change (∑ k, (normalColumn j (rows (rowIndex p)).1 k -
    normalColumn j (rows (rowIndex p)).2 k) * weighted h p k) =
      TangentIntervals.derivative h expanded xscale p j
  simp only [hcol, TangentIntervals.derivative, TangentArithmetic.rowDifference, Int.cast_sub, sub_div]

theorem derivative_normal (h : Matrix (Fin 6) (Fin 6) ℂ) (z : NormalTarget) :
    phaseDerivative h (normalCombination (fun j => z j)) =
      Matrix.toEuclideanLin (physicalNormal h) z := by
  rw [normalCombination, map_sum]
  apply PiLp.ext
  intro p
  let project : GramTarget →ₗ[ℝ] ℝ :=
    (LinearMap.proj p).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 30 => ℝ)).toLinearEquiv.toLinearMap
  change project (∑ j, phaseDerivative h (z j • normalColumn j)) = ∑ j, physicalNormal h p j * z j
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  change z j * phaseDerivative h (normalColumn j) p = _
  rw [derivative_column, mul_comm]

private theorem tangent_add (m : SeedMatrix) (a b : TangentNormal) (k : Fin 4) :
    tangentColumn m (a + b) k = tangentColumn m a k + normalCombination (fun j => b j k) := by
  simp only [tangentColumn, normalCombination, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  abel

/-- Projected Gram linearization and the stored tangent error hold for the same chart coefficients. -/
theorem projected_tangent (h : Matrix (Fin 6) (Fin 6) ℂ) (b : TangentArithmetic.Inverse)
    (m : SeedMatrix) (a0 : TangentNormal) (stored : Fin 4 → Phase)
    (defect : ∀ v : NormalTarget,
      ‖v - Matrix.toEuclideanLin (leftMatrix b) (Matrix.toEuclideanLin (physicalNormal h) v)‖ ≤
        ‖v‖ / 2048)
    (left_norm : ∀ y : GramTarget, ‖Matrix.toEuclideanLin (leftMatrix b) y‖ ≤ 16 * ‖y‖)
    (residual : ∀ k, ‖phaseDerivative h (tangentColumn m a0 k)‖ ≤ (1 : ℝ) / 1048576)
    (adjusted : ∀ k, ‖flatten (tangentColumn m a0 k) - flatten (stored k)‖ ≤
      (1 : ℝ) / 1073741824) :
    ∃ a : TangentNormal, ∀ k,
      Matrix.toEuclideanLin (leftMatrix b) (phaseDerivative h (tangentColumn m a k)) = 0 ∧
        ‖flatten (tangentColumn m a k) - flatten (stored k)‖ ≤ (1 : ℝ) / 32768 := by
  let A := Matrix.toEuclideanLin (physicalNormal h)
  let B := Matrix.toEuclideanLin (leftMatrix b)
  have corrected (k : Fin 4) : ∃ v : NormalTarget,
      B (A v) = -B (phaseDerivative h (tangentColumn m a0 k)) :=
    TangentError.solve_projected A B _ defect
  choose v cancel using corrected
  let changes : TangentNormal := fun i j => v j i
  let a := a0 + changes
  refine ⟨a, fun k => ⟨?_, ?_⟩⟩
  have spl : tangentColumn m a k = tangentColumn m a0 k + normalCombination (fun j => v k j) :=
    tangent_add m a0 changes k
  · change B (phaseDerivative h (tangentColumn m a k)) = 0
    rw [spl, map_add, derivative_normal, map_add]
    change B (phaseDerivative h (tangentColumn m a0 k)) + B (A (v k)) = 0
    rw [cancel]
    exact add_neg_cancel _
  · have projected : ‖B (A (v k))‖ ≤ 16 * ((1 : ℝ) / 1048576) := by
      rw [cancel, norm_neg]
      exact (left_norm _).trans (mul_le_mul_of_nonneg_left (residual k) (by norm_num))
    have lift : ‖flatten (tangentColumn m a k) - flatten (tangentColumn m a0 k)‖ ≤
        (1 + (1 : ℝ) / 10000000000) * ‖v k‖ := by
      rw [spl, map_add, add_sub_cancel_left]
      simpa [frameBound] using normal_bound (v k)
    exact TangentError.frame_le A B (v k) _ _ _ (defect (v k)) projected lift (adjusted k)

run_cmd do
  for nm in [``derivative_scaled, ``derivative_normal, ``projected_tangent] do
    for ax in ← Lean.collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TangentProjection
