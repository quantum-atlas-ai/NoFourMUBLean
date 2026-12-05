module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A robust left-inverse certificate for the source's rectangular normal Jacobian
oq_supports: mub6
-/

@[expose] public section

open Matrix

namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram

abbrev N := Fin 21
abbrev K := Fin 30

noncomputable def lift {m n : Type*} (a : Matrix m n ℚ) : Matrix m n ℝ := a.map (Rat.castHom ℝ)

abbrev good (b : Matrix N K ℚ) (m : Matrix K N ℚ) : Prop := ∀ i,
  (∑ j, |((1:Matrix N N ℚ)-b*m) i j|) ≤ 1/3 ∧ (∑ k, |b i k|) ≤ 5

private theorem lift_mul (b : Matrix N K ℚ) (m : Matrix K N ℚ) :
    lift (b*m) = lift b * lift m := by
  ext i j
  simp [lift,Matrix.mul_apply]

private theorem real_bounds {b : Matrix N K ℚ} {m : Matrix K N ℚ} (h : good b m) (i : N) :
    (∑ j, |((1:Matrix N N ℝ)-lift b*lift m) i j|) ≤ 1/3 ∧ (∑ k, |lift b i k|) ≤ 5 := by
  have e : lift ((1:Matrix N N ℚ)-b*m) = (1:Matrix N N ℝ)-lift b*lift m := by
    rw [← lift_mul]
    ext k j
    by_cases eq : k=j <;> simp [lift,eq]
  rw [← e]
  constructor
  · change (∑ j, |((((1:Matrix N N ℚ)-b*m) i j:ℚ):ℝ)|) ≤ 1/3
    have r := (Rat.cast_le (K:=ℝ)).mpr (h i).1
    simpa only [Rat.cast_sum,Rat.cast_abs,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using r
  · change (∑ k, |(b i k:ℝ)|) ≤ 5
    have r := (Rat.cast_le (K:=ℝ)).mpr (h i).2
    simpa only [Rat.cast_sum,Rat.cast_abs,Rat.cast_ofNat] using r

private theorem preconditioned_row {b : Matrix N K ℚ} {m : Matrix K N ℚ} (hb : good b m)
    (a : Matrix K N ℝ) (ha : ∀ k j, |lift m k j-a k j| ≤ 1/256) (i : N) :
    (∑ j, |((1:Matrix N N ℝ)-lift b*a) i j|) < 1 := by
  obtain ⟨href,hbrow⟩ := real_bounds hb i
  have small (j : N) : |(lift b*(lift m-a)) i j| ≤ 5/256 := by
    rw [Matrix.mul_apply]
    calc
      _ ≤ ∑ k, |lift b i k * (lift m-a) k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |lift b i k| *(1/256) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul,Matrix.sub_apply]
        exact mul_le_mul_of_nonneg_left (ha k j) (abs_nonneg _)
      _ = (∑ k, |lift b i k|) * (1/256) := (Finset.sum_mul ..).symm
      _ ≤ _ := by linarith
  have eq : (1:Matrix N N ℝ)-lift b*a = ((1:Matrix N N ℝ)-lift b*lift m) + lift b*(lift m-a) := by
    rw [Matrix.mul_sub]; abel
  rw [eq]
  calc
    _ ≤ ∑ j, (|((1:Matrix N N ℝ)-lift b*lift m) i j|+5/256) := by
      apply Finset.sum_le_sum
      intro j _
      exact (abs_add_le _ _).trans (add_le_add le_rfl (small j))
    _ < _ := by
      have c : (∑ _ : N, (5:ℝ)/256) = 105/256 := by norm_num
      rw [Finset.sum_add_distrib,c]
      linarith only [href]

theorem left_mul_det_ne_zero {b : Matrix N K ℚ} {m : Matrix K N ℚ} (hb : good b m)
    (a : Matrix K N ℝ) (ha : ∀ k j, |lift m k j-a k j| ≤ 1/256) : (lift b*a).det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  let p := lift b*a
  have h : (∑ j, |((1:Matrix N N ℝ)-p) i j|) < 1 := preconditioned_row hb a ha i
  rw [← Finset.sum_erase_add Finset.univ (fun j => |((1:Matrix N N ℝ)-p) i j|) (Finset.mem_univ i)] at h
  have hrow : (∑ j ∈ Finset.univ.erase i, |((1:Matrix N N ℝ)-p) i j|) = ∑ j ∈ Finset.univ.erase i, |p i j| := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1.symm]
  rw [hrow] at h
  simp only [Matrix.sub_apply,Matrix.one_apply_eq] at h
  have hdiag : (1:ℝ) ≤ |1-p i i| + |p i i| := by simpa using abs_add_le (1-p i i) (p i i)
  change (∑ j ∈ Finset.univ.erase i, ‖p i j‖) < ‖p i i‖
  simp only [Real.norm_eq_abs]
  linarith only [h,hdiag]

/-- An invertible preconditioned matrix gives the rectangular Jacobian full column rank. -/
theorem gram_of_preconditioner (b : Matrix N K ℝ) (a : Matrix K N ℝ)
    (hdet : (b*a).det ≠ 0) :
    (aᵀ*a).PosDef ∧ (aᵀ*a).det ≠ 0 ∧ ((aᵀ*a)⁻¹*aᵀ)*a=1 := by
  have hunit : IsUnit (b*a) := (b*a).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj : Function.Injective a.mulVec := by
    intro x y e
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    simpa only [← Matrix.mulVec_mulVec] using congrArg b.mulVec e
  have pos : (aᵀ*a).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.PosDef.conjTranspose_mul_self a hinj
  have u := Matrix.mulVec_injective_iff_isUnit.mp pos.mulVec_injective
  have ud := (aᵀ*a).isUnit_iff_isUnit_det.mp u
  exact ⟨pos,isUnit_iff_ne_zero.mp ud, by rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ud]⟩

/-- For every rectangular Jacobian in the stated entry box, the exact positive Gram and
its unique canonical Gram left inverse satisfy the source's identities. -/
theorem gram_inverse {b : Matrix N K ℚ} {m : Matrix K N ℚ} (hb : good b m)
    (a : Matrix K N ℝ) (ha : ∀ k j, |lift m k j-a k j| ≤ 1/256) :
    (aᵀ*a).PosDef ∧ (aᵀ*a).det ≠ 0 ∧ ((aᵀ*a)⁻¹*aᵀ)*a=1 :=
  gram_of_preconditioner (lift b) a (left_mul_det_ne_zero hb a ha)

/-- Rescaling the rectangular matrix and the left preconditioner reciprocally preserves the Gram conclusion. -/
theorem gram_scaled {b : Matrix N K ℚ} {m : Matrix K N ℚ} (hb : good b m) (s : ℝ)
    (a : Matrix K N ℝ) (ha : ∀ k j, |lift m k j-s*a k j| ≤ 1/256) :
    (aᵀ*a).PosDef ∧ (aᵀ*a).det ≠ 0 ∧ ((aᵀ*a)⁻¹*aᵀ)*a=1 := by
  apply gram_of_preconditioner (s • lift b)
  rw [Matrix.smul_mul, ← Matrix.mul_smul]
  exact left_mul_det_ne_zero hb (s • a) ha

end QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram
