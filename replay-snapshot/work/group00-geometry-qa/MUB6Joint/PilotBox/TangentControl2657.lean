import MUB6Joint.PilotBox.TangentArithmetic2657
import MUB6Joint.PilotBox.TangentAdjustment
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TangentControl2657
open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open MatchedPhaseError (flatten tangent)
open PhysicalNormalMap (Parameters)
open TangentArithmetic
open TangentMatrixBounds (energy energy_le action)

private abbrev u := Group01.seed2657.frame
private abbrev m := TangentArithmetic.Seed2657.frameCorners
private abbrev src := MUB6Joint.PilotBox.PublishedCenters.Seed2657.tables
private abbrev inv := TangentArithmetic.Seed2657.inverse

/-- The chart tangent attached to the original seed and parameter matrix after centering. -/
noncomputable def phaseFrame := TangentCoordinates.ofScaled (corrected u m) (correctedScale u)

/-- The centered correction meets the budget relative to the original stored tangent. -/
theorem correction (p : Parameters) :
    ‖flatten (tangent phaseFrame p) - flatten (tangent (TangentAdjustment.stored u) p)‖ ≤
      (1 / 1073741824 : ℝ) * ‖p‖ :=
  TangentAdjustment.corrected_le u m (by decide +kernel)
    TangentArithmetic.Seed2657.scale_pos TangentArithmetic.Seed2657.adjustment p

private theorem stored_bound (p : Parameters) :
    ‖flatten (tangent (TangentAdjustment.stored u) p)‖ ≤
      ((u.lam : ℝ) / u.den) * ‖p‖ := by
  have ok := Group01.seed2657_checked
  simp only [Witness.check, Bool.and_eq_true] at ok
  have bound := (u.bounds ok.1).2.2.2 (fun j => p j)
  have eval (ij : NormalBasis.Cell) :
      flatten (tangent (TangentAdjustment.stored u) p) ij = u.tangent (fun j => p j) ij.1 ij.2 := by
    change (tangent (TangentAdjustment.stored u) p) ij.1 ij.2 = _
    simp only [tangent, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      TangentAdjustment.stored, QatlibOpenQuestions.MUB6.TangentGram.Frame.tangent]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq p]
  simpa only [eval, Real.norm_eq_abs, sq_abs] using bound

/-- The actual corrected phase tangent has the required full operator bound. -/
theorem phase_norm (p : Parameters) :
    ‖flatten (tangent phaseFrame p)‖ ≤ (1 + 1/10^8 : ℝ) * ‖p‖ := by
  let a := flatten (tangent phaseFrame p)
  let b := flatten (tangent (TangentAdjustment.stored u) p)
  have triangle : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by simpa only [sub_add_cancel] using norm_add_le (a-b) b
  refine triangle.trans ((add_le_add (correction p) (stored_bound p)).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  norm_num [u, Group01.seed2657]

/-- The rational approximate left inverse acts with norm at most the recorded integer cap. -/
theorem projection (x : EuclideanSpace ℝ (Fin 30)) :
    ‖Matrix.toEuclideanLin (TangentDefect.leftMatrix inv) x‖ ≤ 13 * ‖x‖ := by
  let a := TangentDefect.leftMatrix inv
  let magnitudes : Matrix (Fin 21) (Fin 30) ℤ := Matrix.of fun i j => absInt (inv i j)
  have pos : (0 : ℝ) < inverseScale := by norm_num [inverseScale]
  have exact_entry (i j) : |a i j| ≤ (magnitudes i j : ℝ) / (inverseScale : ℝ) := by
    simp only [a, magnitudes, Matrix.of_apply, TangentDefect.leftMatrix, abs_div, abs_of_pos pos,
      TangentIntervals.cast_absInt, le_refl]
  have e := energy_le a magnitudes inverseScale (by norm_num [inverseScale]) exact_entry
  apply action a 13 (by norm_num) _ x
  refine e.trans ?_
  simp only [magnitudes, Matrix.of_apply, Int.cast_sum, Int.cast_pow, TangentIntervals.cast_absInt, sq_abs]
  apply (div_le_iff₀ (sq_pos_of_pos pos)).mpr
  exact_mod_cast TangentArithmetic.Seed2657.inverse_norm

/-- The genuine physical Gram derivative along the corrected tangent has the source residual bound. -/
theorem tangent_residual (actual : Matrix (Fin 6) (Fin 6) ℂ)
    (within : ∀ i j, (box src (1/2^26) i j).Mem (actual i j)) (p : Parameters) :
    ‖Matrix.toEuclideanLin (Matrix.of (TangentIntervals.derivative actual
      (corrected u m) (correctedScale u))) p‖ ≤ (1/1048576 : ℝ) * ‖p‖ := by
  let den := productScale * correctedScale u
  let a : Matrix (Fin 30) (Fin 4) ℝ :=
    Matrix.of (TangentIntervals.derivative actual (corrected u m) (correctedScale u))
  let numerators : Matrix (Fin 30) (Fin 4) ℤ := Matrix.of fun i j =>
    absInt (mid src (corrected u m) i j) + radius src (corrected u m) i j
  have d : 0 < den := mul_pos (by norm_num [productScale]) TangentArithmetic.Seed2657.scale_pos
  have dr : (0 : ℝ) < den := by exact_mod_cast d
  have entry (i j) : |a i j| ≤ (numerators i j : ℝ) / (den : ℝ) := by
    simpa only [a, numerators, Matrix.of_apply, den, Int.cast_mul] using
      TangentDefect.residual_entry src actual within TangentArithmetic.Seed2657.scaled_weights
        (corrected u m) (correctedScale u) TangentArithmetic.Seed2657.scale_pos i j
  apply action a (1/1048576) (by norm_num) _ p
  refine (energy_le a numerators den d entry).trans ?_
  have budget : ((∑ i, ∑ j, (numerators i j)^2 : ℤ) : ℝ) * (1048576 : ℝ)^2 ≤ (den : ℝ)^2 := by
    have e : (∑ i, ∑ j, (numerators i j)^2 : ℤ) = ∑ j, residualColumn src u m j := by
      rw [Finset.sum_comm]
      rfl
    rw [e]
    exact_mod_cast TangentArithmetic.Seed2657.residual
  apply (div_le_iff₀ (sq_pos_of_pos dr)).mpr
  nlinarith only [budget]

#print axioms correction
#print axioms phase_norm
#print axioms projection
#print axioms tangent_residual
run_cmd do
  for axiomRoot in [``correction, ``phase_norm, ``projection, ``tangent_residual] do
    for ax in ← Lean.collectAxioms axiomRoot do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TangentControl2657
