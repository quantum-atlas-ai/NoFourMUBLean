module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalGramLowerData
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A quantitative Euclidean norm bound for the first normal Gram left inverse
oq_supports: mub6
-/

@[expose] public section

open Matrix

namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0

def energy {n : Type*} [Fintype n] (v : n → ℝ) : ℝ := ∑ i, (v i)^2
noncomputable def length {n : Type*} [Fintype n] (v : n → ℝ) : ℝ := Real.sqrt (energy v)

theorem energy_nonneg {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ energy v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)
theorem length_nonneg {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ length v := Real.sqrt_nonneg _
theorem square_length {n : Type*} [Fintype n] (v : n→ℝ) : length v^2 = energy v :=
  Real.sq_sqrt (energy_nonneg v)

private theorem energy_dot {n : Type*} [Fintype n] (v : n → ℝ) : energy v=v ⬝ᵥ v := by
  simp [energy,dotProduct,pow_two]

private theorem trans_pair {m n : Type*} [Fintype n] [Fintype m] (a : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (a *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (aᵀ *ᵥ y) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem length_add {n : Type*} [Fintype n] (v w : n→ℝ) : length (v+w)≤length v+length w := by
  have c := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v w
  change (∑ i, v i*w i) ≤ length v*length w at c
  have e : energy (v+w) = energy v + energy w + 2*∑ i, v i*w i := by
    simp only [energy,Pi.add_apply,add_sq,Finset.sum_add_distrib,Finset.mul_sum]
    ring
  have hn := add_nonneg (length_nonneg v) (length_nonneg w)
  apply (sq_le_sq₀ (length_nonneg _) hn).mp
  rw [square_length,e,add_sq,square_length,square_length]
  linarith only [c]

private theorem lift_apply {m n : Type*} (a : Matrix m n ℚ) (i : m) (j : n) :
    lift a i j = (a i j:ℝ) := rfl

private theorem reference_identity :
    (lift reference)ᵀ*lift reference-(9/16:ℝ) • (1:Matrix N N ℝ) =
      lift lower * Matrix.diagonal (fun k => (pivots k:ℝ)) * (lift lower)ᵀ := by
  have actual : lift reference = Matrix.of (fun (k : K) (j : N) => (reference k j:ℝ)) := by
    ext k j; rfl
  rw [actual]
  ext i j
  have r := congrArg (fun v : ℚ => (v:ℝ)) (reference_ldl i j)
  by_cases e : i=j <;>
    simpa [lift_apply,Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.mul_diagonal,
      Matrix.diagonal_apply,e,smul_eq_mul] using r

theorem reference_pos : ((lift reference)ᵀ*lift reference-(9/16:ℝ) • (1:Matrix N N ℝ)).PosSemidef := by
  rw [reference_identity]
  have diag : (Matrix.diagonal fun k => (pivots k:ℝ)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun k => (Rat.cast_nonneg.mpr (pivots_positive k).le)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using diag.mul_mul_conjTranspose_same (lift lower)

theorem reference_expands (x : N → ℝ) : (3/4)*length x ≤ length (lift reference *ᵥ x) := by
  let m := lift reference
  have h := reference_pos.dotProduct_mulVec_nonneg x
  have eq : energy (m*ᵥx) = x ⬝ᵥ ((mᵀ*m)*ᵥx) := by
    rw [energy_dot,trans_pair,Matrix.mulVec_mulVec]
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul] at h
  change 0 ≤ x ⬝ᵥ ((mᵀ*m)*ᵥx) - (9/16)*(x ⬝ᵥ x) at h
  rw [← eq,← energy_dot] at h
  apply (sq_le_sq₀ (mul_nonneg (by norm_num) (length_nonneg _)) (length_nonneg _)).mp
  rw [mul_pow,square_length,square_length]
  linarith only [h]

private theorem perturbation (a : Matrix K N ℝ) (h : ∀ i j, |lift reference i j-a i j| ≤ 1/256) (x : N→ℝ) :
    length ((lift reference-a)*ᵥx) ≤ (26/256)*length x := by
  let e := lift reference-a
  have row (i : K) : ((e*ᵥ x) i)^2 ≤ (21/256^2)*energy x := by
    have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (e i) x
    apply c.trans
    apply mul_le_mul_of_nonneg_right _ (energy_nonneg x)
    calc
      _ ≤ ∑ _ : N, ((1:ℝ)/256)^2 := Finset.sum_le_sum fun j _ => by
        apply (sq_le_sq).mpr
        rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1/256)]
        simpa only [e,Matrix.sub_apply] using h i j
      _ = _ := by norm_num
  have hs : energy (e*ᵥx) ≤ 30*((21/256^2)*energy x) := by
    calc
      _ ≤ ∑ _ : K, ((21:ℝ)/256^2)*energy x := Finset.sum_le_sum fun i _ => row i
      _ = _ := by simp [K]
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg (by norm_num) (length_nonneg _))).mp
  rw [square_length,mul_pow,square_length]
  nlinarith only [hs,energy_nonneg x]

theorem box_expands (a : Matrix K N ℝ) (h : ∀ i j, |lift reference i j-a i j| ≤ 1/256) (x : N→ℝ) :
    (5/8)*length x ≤ length (a*ᵥx) := by
  have e : lift reference*ᵥx = a*ᵥx + (lift reference-a)*ᵥx := by rw [Matrix.sub_mulVec]; abel
  have t := length_add (a*ᵥx) ((lift reference-a)*ᵥx)
  rw [← e] at t
  linarith only [reference_expands x,perturbation a h x,t,length_nonneg x]

noncomputable def canonicalLeft (a : Matrix K N ℝ) : Matrix N K ℝ := (aᵀ*a)⁻¹*aᵀ

theorem projected_and_residual (a : Matrix K N ℝ) (unit : IsUnit (aᵀ*a).det) (y : K→ℝ) :
    length (a*ᵥ(canonicalLeft a*ᵥy)) ≤ length y ∧ length (y-a*ᵥ(canonicalLeft a*ᵥy))≤length y := by
  let x := canonicalLeft a*ᵥy
  let v := a*ᵥx
  have eq : aᵀ*ᵥ(y-v)=0 := by
    rw [Matrix.mulVec_sub]
    change aᵀ*ᵥy - aᵀ*ᵥ(a*ᵥ(((aᵀ*a)⁻¹*aᵀ)*ᵥy))=0
    simp only [Matrix.mulVec_mulVec]
    have inv : (aᵀ*a)*((aᵀ*a)⁻¹*aᵀ)=aᵀ := by
      rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ unit,Matrix.one_mul]
    rw [← Matrix.mul_assoc,inv,sub_self]
  have orth : v ⬝ᵥ (y-v) = 0 := by
    change (a*ᵥx) ⬝ᵥ (y-v)=0
    rw [trans_pair,eq,dotProduct_zero]
  have e : energy y = energy v + 2*(v ⬝ᵥ (y-v)) + energy (y-v) := by
    simp only [energy,dotProduct,Pi.sub_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [orth,mul_zero,add_zero] at e
  constructor
  · apply Real.sqrt_le_sqrt
    change energy v ≤ energy y
    linarith only [e,energy_nonneg (y-v)]
  · apply Real.sqrt_le_sqrt
    change energy (y-v) ≤ energy y
    linarith only [e,energy_nonneg v]

/-- Euclidean induced norm of the exact Gram left inverse on every entry of the certified source box. -/
theorem inverse_norm (a : Matrix K N ℝ) (h : ∀ i j, |lift reference i j-a i j| ≤ 1/256) (y : K→ℝ) :
    length (canonicalLeft a*ᵥy) ≤ (8/5)*length y := by
  have p := (enclosed_gram a h).2.1
  have c := (box_expands a h (canonicalLeft a*ᵥy)).trans (projected_and_residual a (isUnit_iff_ne_zero.mpr p) y).1
  linarith only [c]

end QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0
