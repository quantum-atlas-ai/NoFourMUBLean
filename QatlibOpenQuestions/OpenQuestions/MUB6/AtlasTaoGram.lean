module
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
oq_supports: mub6

# A rational sum-of-squares certificate at Tao's cubic matrix

For the 15 unordered pairs of rows the Jacobian Gram matrix of the phase
equations has half-integer entries. The arrays below use twice that Gram
matrix and 36 times the orthogonal projection onto arrays of zero row and
column sums. Their difference admits a small exact Gram factorization.
-/

@[expose] public section

set_option autoImplicit false
open Matrix
open scoped Matrix

namespace QatlibDev.OpenQuestions.MUB6.TaoGram

abbrev Site := Fin 6 × Fin 6

/-- Exponents of the third root of unity at the Tao centre, in upstream row order. -/
def exponent : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0,0,0,0,0,0; 0,0,1,1,2,2; 0,1,0,2,2,1;
     0,1,2,0,1,2; 0,2,2,1,0,1; 0,2,1,2,1,0]

/-- Twice the real part of a cubic phase of exponent `e`. -/
def twiceRealPhase (e : ℤ) : ℤ := if e % 3 = 0 then 2 else -1

/-- Twice the real Jacobian Gram matrix, from the unordered row-pair formula. -/
def twiceGram (x y : Site) : ℤ :=
  if x = y then 10 else
    -twiceRealPhase (exponent x.1 x.2 - exponent y.1 x.2 -
      exponent x.1 y.2 + exponent y.1 y.2)

/-- The contribution of a fixed pair of columns to the real Gram entry. For sites
in one row, sum over all five row pairs containing that row. For sites in
different rows there is only the pair formed by those two rows, with opposite signs. -/
def rowPairGram (x y : Site) : ℤ :=
  if x.1 = y.1 then
    ∑ b : Fin 6, if b = x.1 then 0 else
      twiceRealPhase (exponent x.1 x.2 - exponent b x.2 - exponent x.1 y.2 + exponent b y.2)
  else
    -twiceRealPhase (exponent x.1 x.2 - exponent y.1 x.2 - exponent x.1 y.2 + exponent y.1 y.2)

theorem rowPairGram_eq (x y : Site) : rowPairGram x y = twiceGram x y := by
  obtain ⟨a, c⟩ := x
  obtain ⟨b, d⟩ := y
  by_cases hab : a = b
  · subst b
    fin_cases a <;> fin_cases c <;> fin_cases d <;> decide +kernel
  · have hne : (a, c) ≠ (b, d) := fun h => hab (congrArg Prod.fst h)
    simp [rowPairGram, twiceGram, hab, hne]

/-- Numerator of the projection which subtracts row and column means and adds the grand mean. -/
def horizontal36 (x y : Site) : ℤ :=
  (if x = y then 36 else 0) - (if x.1 = y.1 then 6 else 0) -
    (if x.2 = y.2 then 6 else 0) + 1

def residual (x y : Site) : ℤ := 4 * twiceGram x y - horizontal36 x y

-- Closed finite arithmetic; no external matrix or arithmetic oracle.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem residual_gram (i j : Site) :
    ∑ k : Site, residual k i * residual k j = 60 * residual i j := by
  obtain ⟨a, b⟩ := i
  obtain ⟨c, d⟩ := j
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel


/-- Matrices over the reals associated with an integer table. -/
def realMatrix (M : Site → Site → ℤ) : Matrix Site Site ℝ := fun i j => (M i j : ℝ)

/-- Positivity of the residual is a consequence of the integer SOS factorization. -/
theorem residual_energy_nonneg (x : Site → ℝ) :
    0 ≤ x ⬝ᵥ (realMatrix residual *ᵥ x) := by
  let R := realMatrix residual
  have hR : Rᵀ * R = (60 : ℝ) • R := by
    ext i j
    change ∑ k : Site, (residual k i : ℝ) * (residual k j : ℝ) = 60 * (residual i j : ℝ)
    exact_mod_cast residual_gram i j
  have hs : 0 ≤ (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hR,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hs
  exact nonneg_of_mul_nonneg_right hs (by norm_num)

/-- Subtracting the row and column means fixes every horizontal direction. -/
theorem horizontal_projection (x : Site → ℝ)
    (hrow : ∀ r, ∑ c, x (r, c) = 0) (hcol : ∀ c, ∑ r, x (r, c) = 0) :
    realMatrix horizontal36 *ᵥ x = (36 : ℝ) • x := by
  have allZero : ∑ j : Site, x j = 0 := by simp [Fintype.sum_prod_type, hrow]
  ext i
  change ∑ j : Site, (horizontal36 i j : ℝ) * x j = 36 * x i
  have entry (j : Site) : (horizontal36 i j : ℝ) * x j =
      (if i = j then 36 * x j else 0) - (if i.1 = j.1 then 6 * x j else 0) -
      (if i.2 = j.2 then 6 * x j else 0) + x j := by
    simp [horizontal36, Int.cast_sub, Int.cast_add, sub_mul, add_mul, ite_mul]
  simp_rw [entry]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, allZero]
  have rows : (∑ j : Site, if i.1 = j.1 then 6 * x j else 0) = 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro a _
    by_cases h : i.1 = a
    · simp [h, ← Finset.mul_sum, hrow]
    · simp [h]
  have cols : (∑ j : Site, if i.2 = j.2 then 6 * x j else 0) = 0 := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, hcol]
  simp [rows, cols]

/-- On the horizontal 25-dimensional space, twice the Tao Gram form has lower
bound 9. Dividing by two recovers the squared singular-value bound 9/2. -/
theorem tao_gram_gap (x : Site → ℝ)
    (hrow : ∀ r, ∑ c, x (r, c) = 0) (hcol : ∀ c, ∑ r, x (r, c) = 0) :
    9 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (realMatrix twiceGram *ᵥ x) := by
  have h := residual_energy_nonneg x
  have e : realMatrix residual = (4 : ℝ) • realMatrix twiceGram - realMatrix horizontal36 := by
    ext i j
    simp [realMatrix, residual, Matrix.smul_apply]
  rw [e, Matrix.sub_mulVec, Matrix.smul_mulVec, horizontal_projection x hrow hcol,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- The lower bound on the actual cubic row-pair coefficient table. -/
theorem tao_rowPair_gap (x : Site → ℝ)
    (hrow : ∀ r, ∑ c, x (r, c) = 0) (hcol : ∀ c, ∑ r, x (r, c) = 0) :
    9 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (realMatrix rowPairGram *ᵥ x) := by
  have h : rowPairGram = twiceGram := funext fun i => funext fun j => rowPairGram_eq i j
  rw [h]
  exact tao_gram_gap x hrow hcol

end QatlibDev.OpenQuestions.MUB6.TaoGram
