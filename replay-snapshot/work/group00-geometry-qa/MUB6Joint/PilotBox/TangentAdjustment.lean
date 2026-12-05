import MUB6Joint.PilotBox.TangentMatrixBounds
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedPhaseError
import Mathlib.Tactic.FieldSimp
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TangentAdjustment
open Matrix
open QatlibOpenQuestions.MUB6.TangentGram (Frame)
open QatlibOpenQuestions.MUB6.SeedAtlas
open NormalBasis (Cell Phase)
open MatchedPhaseError (flatten tangent)
open PhysicalNormalMap (Parameters)
open TangentArithmetic TangentMatrixBounds

/-- The affine tangent array appearing in the original published enclosure. -/
noncomputable def stored (u : Frame) (k : Fin 4) : Phase :=
  fun i j => (u.u i j k : ℝ) / (u.den : ℝ)

private def numerator (u : Frame) (m : Matrix (Fin 4) (Fin 4) ℚ) : Matrix Cell (Fin 4) ℤ :=
  Matrix.of fun i k => corrected u m i.1 i.2 k - (36 * chartScale) * u.u i.1 i.2 k

private theorem numerator_sum (u : Frame) (m : Matrix (Fin 4) (Fin 4) ℚ) :
    (∑ i : Cell, ∑ j, (numerator u m i j)^2) = ∑ j, correctionColumn u m j := by
  rw [Finset.sum_comm]
  simp only [numerator, Matrix.of_apply, correctionColumn, Fintype.sum_prod_type]

/-- The integer correction test controls the discrepancy for every real parameter direction. -/
theorem corrected_le (u : Frame) (m : Matrix (Fin 4) (Fin 4) ℚ)
    (hd : 0 < u.den) (hs : 0 < correctedScale u)
    (check : (∑ k : Fin 4, correctionColumn u m k) * (2^30 : ℤ)^2 ≤ (correctedScale u)^2)
    (p : Parameters) :
    ‖flatten (tangent (TangentCoordinates.ofScaled (corrected u m) (correctedScale u)) p) -
      flatten (tangent (stored u) p)‖ ≤ ((1 : ℝ) / 1073741824) * ‖p‖ := by
  let s := correctedScale u
  let a : Matrix Cell (Fin 4) ℝ := Matrix.of fun i k => (numerator u m i k : ℝ) / (s : ℝ)
  have sp : (0 : ℝ) < s := by exact_mod_cast hs
  have dp : (0 : ℝ) < u.den := by exact_mod_cast hd
  have bound := energy_le a (Matrix.of fun i j => absInt (numerator u m i j)) s hs (by
    intro i j
    simp only [a, Matrix.of_apply, abs_div, abs_of_pos sp, TangentIntervals.cast_absInt, le_refl])
  have real_check : (∑ i : Cell, ∑ j, (numerator u m i j : ℝ)^2) * (1073741824 : ℝ)^2 ≤ (s : ℝ)^2 := by
    rw [← numerator_sum] at check
    exact_mod_cast check
  have energy_ok : energy a ≤ ((1 : ℝ) / 1073741824)^2 := by
    refine bound.trans ?_
    simp only [Matrix.of_apply, Int.cast_sum, Int.cast_pow, TangentIntervals.cast_absInt, sq_abs]
    apply (div_le_iff₀ (sq_pos_of_pos sp)).mpr
    nlinarith only [real_check]
  have apply_eq (i : Cell) (k : Fin 4) :
      TangentCoordinates.ofScaled (corrected u m) s k i.1 i.2 - stored u k i.1 i.2 =
        a i k := by
    change (corrected u m i.1 i.2 k : ℝ) / (s : ℝ) -
        (u.u i.1 i.2 k : ℝ) / (u.den : ℝ) =
      (numerator u m i k : ℝ) / (s : ℝ)
    have hscale : (s : ℝ) = 36 * (chartScale : ℝ) * (u.den : ℝ) := by
      simp only [s, correctedScale, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    simp only [numerator, Matrix.of_apply, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    field_simp [sp.ne', dp.ne']
    rw [hscale]
    ring
  have exact_tangent :
      flatten (tangent (TangentCoordinates.ofScaled (corrected u m) s) p) -
        flatten (tangent (stored u) p) = Matrix.toEuclideanLin a p := by
    rw [← map_sub]
    apply PiLp.ext
    intro i
    change (tangent (TangentCoordinates.ofScaled (corrected u m) s) p -
      tangent (stored u) p) i.1 i.2 = ∑ k, a i k * p k
    simp only [tangent, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [← mul_sub, apply_eq, mul_comm]
  change ‖flatten (tangent (TangentCoordinates.ofScaled (corrected u m) s) p) -
    flatten (tangent (stored u) p)‖ ≤ _
  rw [exact_tangent]
  exact action a _ (by norm_num) energy_ok p

#print axioms corrected_le
run_cmd do
  for ax in ← Lean.collectAxioms ``corrected_le do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TangentAdjustment
