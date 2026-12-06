import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericProjectedInverse
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericQuadratic
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.FineMatrix
open NormalGram.Seed0
open NormalGram (K N)
open FirstTangent (magnitude)

/-- Uniform exact real entry bounds imply a Frobenius operator bound. -/
theorem of_entries {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (d c : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (entry : ∀ i j, |A i j| ≤ d)
    (mass : (Fintype.card m:ℝ)*(Fintype.card n:ℝ)*d^2 ≤ c^2) :
    Op A c := by
  have mag : magnitude A ≤ c := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hc,?_⟩
    calc
      ∑ j, ∑ i, (A i j)^2 ≤ ∑ _j : n, ∑ _i : m, d^2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => (sq_le_sq).mpr
          (by simpa only [abs_of_nonneg hd] using entry i j)
      _ = (Fintype.card m:ℝ)*(Fintype.card n:ℝ)*d^2 := by simp [mul_left_comm,mul_assoc]
      _ ≤ c^2 := mass
  intro x
  exact (GenericQuadratic.matrix_directions A x).trans
    (mul_le_mul_of_nonneg_right mag (length_nonneg _))

theorem comp {m n s : Type*} [Fintype m] [Fintype n] [Fintype s]
    {A : Matrix m n ℝ} {B : Matrix n s ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hA : Op A a) (hB : Op B b) : Op (A*B) (a*b) := by
  intro v
  rw [←Matrix.mulVec_mulVec,mul_assoc]
  exact (hA _).trans (mul_le_mul_of_nonneg_left (hB v) ha)

theorem add {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℝ} {a b : ℝ} (hA : Op A a) (hB : Op B b) :
    Op (A+B) (a+b) := by
  intro v
  rw [Matrix.add_mulVec,add_mul]
  exact (length_add _ _).trans (add_le_add (hA v) (hB v))

theorem neg {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {a : ℝ} (hA : Op A a) : Op (-A) a := by
  intro v
  simpa [Matrix.neg_mulVec,length,energy] using hA v

private theorem dot_length {n : Type*} [Fintype n] (x y : n→ℝ) :
    x ⬝ᵥ y ≤ length x*length y := by
  apply (le_abs_self _).trans
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (length_nonneg _) (length_nonneg _))).mp
  rw [sq_abs,mul_pow,square_length,square_length]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

theorem transpose {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : Op A c) : Op Aᵀ c := by
  intro y
  let x := Aᵀ*ᵥy
  change length x ≤ _
  rcases (length_nonneg x).eq_or_lt with zero|positive
  · rw [←zero]; exact mul_nonneg hc (length_nonneg _)
  have e : length x^2 = y ⬝ᵥ (A*ᵥx) := by
    rw [square_length,show energy x=x ⬝ᵥ x by simp [energy,dotProduct,pow_two]]
    change x ⬝ᵥ (Aᵀ*ᵥy) = _
    exact Matrix.dotProduct_transpose_mulVec A x y
  have t := (dot_length y (A*ᵥx)).trans (mul_le_mul_of_nonneg_left (hA x) (length_nonneg y))
  rw [←e] at t
  apply (le_of_mul_le_mul_right _ positive)
  nlinarith only [t]

theorem inverse_gram (A : Matrix K N ℝ) (unit : IsUnit (Aᵀ*A).det)
    (w : ℝ) (hw : 0≤w) (hW : Op (canonicalLeft A) w) :
    Op ((Aᵀ*A)⁻¹) (w*w) := by
  have symm : (Aᵀ*A)ᵀ=Aᵀ*A := by simp
  have eq : (Aᵀ*A)⁻¹=canonicalLeft A*(canonicalLeft A)ᵀ := by
    rw [canonicalLeft,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_nonsing_inv,symm]
    calc
      _ = ((Aᵀ*A)⁻¹*(Aᵀ*A))*(Aᵀ*A)⁻¹ := by rw [Matrix.nonsing_inv_mul _ unit,Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [eq]
  exact comp hw hW (transpose hw hW)

theorem residual_perturbation (A R : Matrix K N ℝ) (W0 : Matrix N K ℝ)
    (a r w e ρ : ℝ) (ha : 0≤a) (hr : 0≤r) (_hw : 0≤w) (he : 0≤e)
    (hA : Op A a) (hR : Op R r) (hW : Op W0 w) (diff : Op (A-R) e)
    (base : Op (Rᵀ-(Rᵀ*R)*W0) ρ) :
    Op (Aᵀ-(Aᵀ*A)*W0) (ρ+e+(e*a+r*e)*w) := by
  have eq : Aᵀ-(Aᵀ*A)*W0 =
      (Rᵀ-(Rᵀ*R)*W0)+(A-R)ᵀ-(((A-R)ᵀ*A+Rᵀ*(A-R))*W0) := by
    simp only [Matrix.transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul]
    abel
  rw [eq,sub_eq_add_neg]
  exact add (add base (transpose he diff))
    (neg (comp (add_nonneg (mul_nonneg he ha) (mul_nonneg hr he))
      (add (comp he (transpose he diff) hA) (comp hr (transpose hr hR) diff)) hW))

#print axioms residual_perturbation
run_cmd do
  for d in [``of_entries,``inverse_gram,``residual_perturbation] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.FineMatrix
