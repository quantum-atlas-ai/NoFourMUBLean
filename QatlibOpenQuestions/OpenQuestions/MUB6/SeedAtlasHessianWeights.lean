module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterPhaseLift
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGramVariation
import Mathlib.Tactic.FieldSimp

/-!
# A uniform second-variation bound for the physical completion throughout both side boxes
oq_supports: mub6
-/

@[expose] public section

open Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.HessianWeights

open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 StoredJacobian StoredJacobian.Seed0
open ForcedCompletion.Seed0 (actualH)
open CenterPhaseLift (unitPhase actual_phase_close)

/-- The original Gram weights are formed before a horizontal center gauge is chosen. -/
noncomputable def physical (h v : Space) (p : StoredJacobian.P) (k : Fin 6) : ℂ :=
  -actualH h v (rows p).1 k * star (actualH h v (rows p).2 k)

theorem norm_entry (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (i j : Fin 6) :
    ‖actualH h v i j‖ ≤ 1+1/8192 := by
  let u := unitPhase (CenterPhaseLift.dephase stored i j:ℚ)
  have d : ‖actualH h v i j-u‖≤1/8192 := actual_phase_close _ _ hh hv _ _
  have t := norm_add_le (actualH h v i j-u) u
  rw [sub_add_cancel] at t
  have one : ‖u‖=1 := by simp [u,unitPhase,Complex.norm_exp]
  linarith only [d,t,one]

theorem norm_physical (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (p : StoredJacobian.P) (k : Fin 6) :
    ‖physical h v p k‖ ≤ 1001/1000 := by
  rw [physical,norm_mul,norm_neg,norm_star]
  apply (mul_le_mul (norm_entry h v hh hv _ _) (norm_entry h v hh hv _ _) (norm_nonneg _) (by norm_num)).trans
  norm_num

/-- Neither entrywise flatness nor an exact center phase lift is required for this tensor bound. -/
theorem second_bound {z : StoredJacobian.P → Fin 6 → ℂ} (hz : ∀ p k, ‖z p k‖ ≤ 1001/1000)
    (u v : GramVariation.Phase) : (∑ p, ‖GramVariation.bilinear z u v p‖^2) ≤
      (7/2)^2*GramVariation.energy u*GramVariation.energy v := by
  let c : ℝ := 1001/1000
  have positive : 0<c := by norm_num [c]
  let w (p : StoredJacobian.P) (k : Fin 6) := z p k/(c:ℂ)
  have one (p k) : ‖w p k‖≤1 := by
    change ‖z p k/(c:ℂ)‖ ≤ 1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positive]
    exact (div_le_one positive).mpr (hz p k)
  have b := GramVariation.bilinear_global w one u v
  have eq (p : StoredJacobian.P) : GramVariation.bilinear z u v p=(c:ℂ)*GramVariation.bilinear w u v p := by
    rw [GramVariation.bilinear,GramVariation.bilinear,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change _=(c:ℂ)*((z p k/(c:ℂ))*_)
    rw [←mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr positive.ne')]
  calc
    _ = c^2 * ∑ p, ‖GramVariation.bilinear w u v p‖^2 := by
      simp only [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positive,mul_pow,Finset.mul_sum]
    _ ≤ c^2 * (12*GramVariation.energy u*GramVariation.energy v) := mul_le_mul_of_nonneg_left b (sq_nonneg _)
    _ ≤ _ := by
      have ec : c^2*12 ≤ (7/2:ℝ)^2 := by norm_num [c]
      rw [←mul_assoc,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ec (GramVariation.energy_nonneg u))
        (GramVariation.energy_nonneg v)

theorem physical_second (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (u w : GramVariation.Phase) :
    (∑ p, ‖GramVariation.bilinear (physical h v) u w p‖^2) ≤
      (7/2)^2*GramVariation.energy u*GramVariation.energy w :=
  second_bound (norm_physical _ _ hh hv) _ _

end QatlibOpenQuestions.MUB6.SeedAtlas.HessianWeights
