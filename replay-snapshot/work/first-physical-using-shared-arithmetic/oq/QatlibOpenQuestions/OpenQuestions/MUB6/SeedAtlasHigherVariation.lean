module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGramVariation
import Mathlib.Tactic.FieldSimp

/-!
# Arbitrary-order multilinear Gram bounds for the full first-seed predictor
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.GramVariation

open StoredJacobian

theorem delta_abs (v : Phase) (p : P) (k : I6) : |delta v p k| ≤ Real.sqrt (2*energy v) := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt (mul_nonneg (by norm_num) (energy_nonneg v))]
  have bound : delta v p k^2 ≤ pairEnergy v p :=
    Finset.single_le_sum (f:=fun j => delta v p j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  exact bound.trans (single_pair_energy v p)

def factors : List Phase → P → I6 → ℝ
  | [], _, _ => 1
  | v::vs, p, k => delta v p k * factors vs p k

def tailEnergy : List Phase → ℝ
  | [] => 1
  | v::vs => energy v * tailEnergy vs

noncomputable def tailCap : List Phase → ℝ
  | [] => 1
  | v::vs => Real.sqrt (2*energy v) * tailCap vs

private theorem tail_nonneg (vs : List Phase) : 0≤tailCap vs := by
  induction vs with
  | nil => exact zero_le_one
  | cons v vs ih => exact mul_nonneg (Real.sqrt_nonneg _) ih

private theorem tail_bound (vs : List Phase) (p : P) (k : I6) : |factors vs p k|≤tailCap vs := by
  induction vs with
  | nil => simp [factors,tailCap]
  | cons v vs ih =>
    rw [factors,abs_mul,tailCap]
    exact mul_le_mul (delta_abs v p k) ih (abs_nonneg _) (Real.sqrt_nonneg _)

private theorem tail_square (vs : List Phase) : (tailCap vs)^2=2^vs.length*tailEnergy vs := by
  induction vs with
  | nil => simp [tailCap,tailEnergy]
  | cons v vs ih =>
    have nv : 0≤(2:ℝ)*energy v := mul_nonneg (by norm_num) (energy_nonneg _)
    change (Real.sqrt (2*energy v)*tailCap vs)^2 = 2^(vs.length+1)*(energy v*tailEnergy vs)
    rw [mul_pow,Real.sq_sqrt nv,ih,pow_succ]
    ring

theorem bilinear_scaled (z : P→I6→ℂ) (c : ℝ) (hc : 0≤c) (hz : ∀ p k, ‖z p k‖≤c) (u v : Phase) :
    (∑ p, ‖bilinear z u v p‖^2)≤12*c^2*energy u*energy v := by
  rcases hc.eq_or_lt with zero|positive
  · subst c
    have small (p k) : z p k=0 := norm_eq_zero.mp ((hz p k).antisymm (norm_nonneg _))
    simp [bilinear,small]
  let w (p : P) (k : I6) := z p k/(c:ℂ)
  have one (p k) : ‖w p k‖≤1 := by
    change ‖z p k/(c:ℂ)‖≤1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positive]
    exact (div_le_one positive).mpr (hz p k)
  have eq (p : P) : bilinear z u v p=(c:ℂ)*bilinear w u v p := by
    rw [bilinear,bilinear,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change _=(c:ℂ)*((z p k/(c:ℂ))*_)
    rw [←mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr positive.ne')]
  calc
    _ = c^2 * ∑ p, ‖bilinear w u v p‖^2 := by
      simp only [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positive,mul_pow,Finset.mul_sum]
    _ ≤ c^2 * (12*energy u*energy v) := mul_le_mul_of_nonneg_left (bilinear_global w one u v) (sq_nonneg _)
    _ = _ := by ring

/-- A remaining list of directions makes the tensor order exactly its length plus two. -/
noncomputable def mixed (z : P→I6→ℂ) (u v : Phase) (vs : List Phase) : P→ℂ :=
  bilinear (fun p k => z p k*(factors vs p k:ℂ)) u v

theorem mixed_bound (z : P→I6→ℂ) (c : ℝ) (hc : 0≤c) (hz : ∀ p k, ‖z p k‖≤c)
    (u v : Phase) (vs : List Phase) : (∑ p, ‖mixed z u v vs p‖^2) ≤
      12*2^vs.length*c^2*energy u*energy v*tailEnergy vs := by
  have h := bilinear_scaled (fun p k => z p k*(factors vs p k:ℂ)) (c*tailCap vs)
    (mul_nonneg hc (tail_nonneg _)) (fun p k => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (hz _ _) (tail_bound _ _ _) (abs_nonneg _) hc) u v
  apply h.trans_eq
  rw [mul_pow, tail_square]
  ring

end QatlibOpenQuestions.MUB6.SeedAtlas.GramVariation
