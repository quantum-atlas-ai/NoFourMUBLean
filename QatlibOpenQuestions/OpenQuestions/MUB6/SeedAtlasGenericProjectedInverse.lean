module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInversePerturbation
import Mathlib.Tactic.Abel
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.GenericProjectedInverse
open NormalGram.Seed0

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

private theorem normal_eq (a : Matrix K N ℝ) (ua : IsUnit (aᵀ*a).det) :
    aᵀ*(1-a*canonicalLeft a)=0 := by
  rw [Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,canonicalLeft,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ua,
    Matrix.one_mul,sub_self]


private theorem op_weaken {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {s t : ℝ} (h : Op A s) (le : s ≤ t) : Op A t :=
  fun y => (h y).trans (mul_le_mul_of_nonneg_right le (length_nonneg y))

/-- Approximate left inverse retains the row-space structure L*referenceᵀ.
The orthogonal complement of the *actual* column space costs only one
additional reference matrix error, with no inverse of the reference needed. -/
theorem rounded_left_error (A R : Matrix K N ℝ) (L : Matrix N N ℝ)
    (unit : IsUnit (Aᵀ*A).det) (w w0 l δ ε : ℝ)
    (hw0 : 0 ≤ w0) (hl : 0 ≤ l) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (realop : Op (canonicalLeft A) w) (lop : Op L l)
    (refop : Op (L*Rᵀ) w0) (diff : Op (A-R) δ)
    (defect : Op ((L*Rᵀ)*R-1) ε) :
    Op ((L*Rᵀ)-canonicalLeft A) ((ε+w0*δ)*w+l*δ) := by
  let W := canonicalLeft A
  let P : Matrix K K ℝ := 1-A*W
  let S := L*Rᵀ
  have pOp : Op P 1 := by
    intro y
    change length ((1-A*canonicalLeft A)*ᵥy) ≤ 1*length y
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,one_mul]
    exact (projected_and_residual A unit y).2
  have pzero : Aᵀ*P=0 := normal_eq A unit
  have projected : L*(R-A)ᵀ*P=S*P := by
    rw [Matrix.mul_assoc,Matrix.transpose_sub,Matrix.sub_mul,pzero,sub_zero,←Matrix.mul_assoc]
  have first : (S*A-1)*W = S*(A*W)-W := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  have second : S*P = S-S*(A*W) := by
    rw [show P=1-A*W from rfl,Matrix.mul_sub,Matrix.mul_one]
  have identity : S-W = (S*A-1)*W+L*((R-A)ᵀ*P) := by
    rw [←Matrix.mul_assoc L (R-A)ᵀ P,projected,first,second]
    abel
  have residual : S*A-1 = (S*R-1)+S*(A-R) := by
    rw [Matrix.mul_sub]
    abel
  have err : Op (S*A-1) (ε+w0*δ) := by
    rw [residual]
    exact op_add defect (op_comp hw0 refop diff)
  have reverse : Op (R-A) δ := by
    rw [show R-A=-(A-R) by abel]
    exact op_neg diff
  have rest : Op ((R-A)ᵀ*P) (δ*1) := op_comp hδ (op_trans hδ reverse) pOp
  have total := op_add (op_comp (add_nonneg hε (mul_nonneg hw0 hδ)) err realop)
    (op_comp hl lop rest)
  change Op ((S*A-1)*W+L*((R-A)ᵀ*P)) _ at total
  rw [←identity] at total
  simpa only [mul_one] using total

/-- Transport a rounded projected coefficient table. All norm hypotheses
refer to the same true left inverse and the same raw/projected tables. -/
theorem projected_operator {j : Type*} [Fintype j]
    (W W0 : Matrix N K ℝ) (T T0 : Matrix K j ℝ) (C : Matrix N j ℝ)
    (w e t δ c ρ : ℝ) (hw : 0 ≤ w) (he : 0 ≤ e)
    (wo : Op W w) (we : Op (W-W0) e) (top : Op T0 t)
    (te : Op (T-T0) δ) (co : Op C c) (ce : Op (W0*T0-C) ρ) :
    Op (W*T) (c+ρ+w*δ+e*t) := by
  have identity : W*T = C+(W0*T0-C)+W*(T-T0)+(W-W0)*T0 := by
    rw [Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [identity]
  exact op_add (op_add (op_add co ce) (op_comp hw wo te)) (op_comp he we top)

#print axioms rounded_left_error
#print axioms projected_operator
run_cmd do
  for n in [``rounded_left_error,``projected_operator] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.GenericProjectedInverse
