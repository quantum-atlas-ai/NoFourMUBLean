module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalInverseBound

/-!
# Quantitative perturbation of the physical first-center canonical left inverse
oq_supports: mub6
-/

@[expose] public section

open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0

def Op {m n : Type*} [Fintype m] [Fintype n] (a : Matrix m n ℝ) (c : ℝ) : Prop :=
  ∀ v, length (a*ᵥv) ≤ c*length v

private theorem op_comp {m n s : Type*} [Fintype m] [Fintype n] [Fintype s]
    {a : Matrix m n ℝ} {b : Matrix n s ℝ} {c d : ℝ} (hc : 0≤c) (ha : Op a c) (hb : Op b d) :
    Op (a*b) (c*d) := by
  intro v
  rw [←Matrix.mulVec_mulVec,mul_assoc]
  exact (ha _).trans (mul_le_mul_of_nonneg_left (hb v) hc)

private theorem op_add {m n : Type*} [Fintype m] [Fintype n] {a b : Matrix m n ℝ} {c d : ℝ}
    (ha : Op a c) (hb : Op b d) : Op (a+b) (c+d) := by
  intro v
  rw [Matrix.add_mulVec,add_mul]
  exact (length_add _ _).trans (add_le_add (ha v) (hb v))

private theorem op_neg {m n : Type*} [Fintype m] [Fintype n] {a : Matrix m n ℝ} {c : ℝ}
    (ha : Op a c) : Op (-a) c := by
  intro v
  simpa [Matrix.neg_mulVec,length,energy] using ha v

private theorem dot_length {n : Type*} [Fintype n] (x y : n→ℝ) :
    x ⬝ᵥ y ≤ length x*length y := by
  apply (le_abs_self _).trans
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (length_nonneg _) (length_nonneg _))).mp
  rw [sq_abs,mul_pow,square_length,square_length]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

private theorem op_trans {m n : Type*} [Fintype m] [Fintype n] {a : Matrix m n ℝ} {c : ℝ}
    (hc : 0≤c) (ha : Op a c) : Op aᵀ c := by
  intro y
  let x := aᵀ*ᵥy
  change length x ≤ _
  rcases (length_nonneg x).eq_or_lt with zero|positive
  · rw [←zero]; exact mul_nonneg hc (length_nonneg _)
  have e : length x^2 = y ⬝ᵥ (a*ᵥx) := by
    rw [square_length,show energy x=x ⬝ᵥ x by simp [energy,dotProduct,pow_two]]
    change x ⬝ᵥ (aᵀ*ᵥy) = _
    exact Matrix.dotProduct_transpose_mulVec a x y
  have t := (dot_length y (a*ᵥx)).trans (mul_le_mul_of_nonneg_left (ha x) (length_nonneg y))
  rw [←e] at t
  apply (le_of_mul_le_mul_right _ positive)
  nlinarith only [t]

private theorem gram_inverse_eq (a : Matrix K N ℝ) (ua : IsUnit (aᵀ*a).det) :
    (aᵀ*a)⁻¹=canonicalLeft a*(canonicalLeft a)ᵀ := by
  have symm : (aᵀ*a)ᵀ=aᵀ*a := by simp
  rw [canonicalLeft,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_nonsing_inv,symm]
  calc
    _ = ((aᵀ*a)⁻¹*(aᵀ*a))*(aᵀ*a)⁻¹ := by rw [Matrix.nonsing_inv_mul _ ua,Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem normal_eq (a : Matrix K N ℝ) (ua : IsUnit (aᵀ*a).det) :
    aᵀ*(1-a*canonicalLeft a)=0 := by
  rw [Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,canonicalLeft,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ua,
    Matrix.one_mul,sub_self]

/-- The two terms retain the orthogonal projection onto the complement of the reference column space. -/
theorem canonical_difference (a b : Matrix K N ℝ) (ua : IsUnit (aᵀ*a).det) (ub : IsUnit (bᵀ*b).det) :
    canonicalLeft a-canonicalLeft b =
    -(canonicalLeft a*(a-b)*canonicalLeft b)+(aᵀ*a)⁻¹*(a-b)ᵀ*(1-b*canonicalLeft b) := by
  let p : Matrix K K ℝ := 1-b*canonicalLeft b
  have left : canonicalLeft a*a=1 := by
    rw [canonicalLeft,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ua]
  have proj : (aᵀ*a)⁻¹*(a-b)ᵀ*p=canonicalLeft a*p := by
    rw [Matrix.mul_assoc,Matrix.transpose_sub,Matrix.sub_mul,normal_eq b ub,sub_zero,←Matrix.mul_assoc]
    rfl
  change _ = _ + (aᵀ*a)⁻¹*(a-b)ᵀ*p
  rw [proj]
  dsimp only [p]
  have pp : canonicalLeft a*(1-b*canonicalLeft b)=canonicalLeft a-(canonicalLeft a*b)*canonicalLeft b := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc]
  have nn : canonicalLeft a*(a-b)*canonicalLeft b=canonicalLeft b-(canonicalLeft a*b)*canonicalLeft b := by
    rw [Matrix.mul_sub,left,Matrix.sub_mul,Matrix.one_mul]
  rw [pp,nn]
  abel

/-- Source box bounds permit numerical evaluation at a dyadic surrogate left inverse. -/
theorem dyadic_inverse_error (a b : Matrix K N ℝ) (w : Matrix N K ℝ)
    (ha : ∀ i j, |lift reference i j-a i j| ≤ 1/256)
    (hb : ∀ i j, |lift reference i j-b i j| ≤ 1/256)
    (haerr : Op (a-b) (301/10^6))
    (hnerr : Op (bᵀ-(bᵀ*b)*w) (15/10^9)) : Op (canonicalLeft a-w) (31/20000) := by
  have ua := isUnit_iff_ne_zero.mpr (enclosed_gram a ha).2.1
  have ub := isUnit_iff_ne_zero.mpr (enclosed_gram b hb).2.1
  have aw : Op (canonicalLeft a) (8/5) := inverse_norm a ha
  have bw : Op (canonicalLeft b) (8/5) := inverse_norm b hb
  have ga : Op ((aᵀ*a)⁻¹) ((8/5)*(8/5)) := by
    rw [gram_inverse_eq a ua]
    exact op_comp (by norm_num) aw (op_trans (by norm_num) aw)
  have gb : Op ((bᵀ*b)⁻¹) ((8/5)*(8/5)) := by
    rw [gram_inverse_eq b ub]
    exact op_comp (by norm_num) bw (op_trans (by norm_num) bw)
  have project : Op (1-b*canonicalLeft b) 1 := by
    intro y
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,one_mul]
    exact (projected_and_residual b ub y).2
  have diff := op_add
    (op_neg (op_comp (by norm_num) (op_comp (by norm_num) aw haerr) bw))
    (op_comp (by norm_num) (op_comp (by norm_num) ga (op_trans (by norm_num) haerr)) project)
  rw [←canonical_difference a b ua ub] at diff
  have mid : canonicalLeft b-w=(bᵀ*b)⁻¹*(bᵀ-(bᵀ*b)*w) := by
    rw [Matrix.mul_sub,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ub,Matrix.one_mul,canonicalLeft]
  have total := op_add diff (op_comp (by norm_num) gb hnerr)
  rw [←mid,show canonicalLeft a-canonicalLeft b+(canonicalLeft b-w)=canonicalLeft a-w by abel] at total
  intro y
  exact (total y).trans (mul_le_mul_of_nonneg_right (by norm_num) (length_nonneg y))

end QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0
