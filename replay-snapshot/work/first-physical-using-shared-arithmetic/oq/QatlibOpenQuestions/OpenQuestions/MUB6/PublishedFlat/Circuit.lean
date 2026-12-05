module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kernel evaluation and soundness of the released matched-flatness circuits

The arithmetic definitions and proofs follow NoFourMUBs/Identity/{Kronecker,Sparse,Frac,Fast} and NoFourMUBs/L1/{FlatCircuitsBase,FlatData,FlatCircuits,FlatCheckF,FlatCheckTable} at upstream commit 827b48379bf52fc0272654afe54f682f7eb77036. The port changes the namespace and adapts coefficient and Boolean lemmas to the OQ lock.
oq_supports: mub6
-/

/-
MIT License

Copyright (c) 2026 Joseph Tindall and Mateo Cárdenes Wuttig

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

section

/-!
# Polynomial identities by a single big-integer evaluation

A `Circ n` is an integer polynomial circuit in `n` variables.  Suppose its degree in each variable `i`
is at most `D i`, and its coefficients have absolute value below `X`.  If it also vanishes at the
Kronecker point `xᵢ = X ^ ∏_{j > i} (D j + 1)`, then it is the zero polynomial (`eq_zero_of_eval_kpt`),
so it vanishes in every commutative ring.  The point is that a polynomial with bounded coefficients
and degrees is the base-`X` expansion of its value there.

The kernel-decided tests that package these hypotheses are in `Sparse` (`Circ.checkSparse`) and `Fast`.
-/

open MvPolynomial

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Kronecker

/-- Integer polynomial circuits in the variables `Fin n`. -/
inductive Circ (n : ℕ) where
  | var (i : Fin n)
  | const (z : ℤ)
  | add (a b : Circ n)
  | sub (a b : Circ n)
  | mul (a b : Circ n)
  | pow (a : Circ n) (k : ℕ)

namespace Circ

variable {n : ℕ}

instance : Add (Circ n) := ⟨add⟩
instance : Sub (Circ n) := ⟨sub⟩
instance : Mul (Circ n) := ⟨mul⟩
instance : HPow (Circ n) ℕ (Circ n) := ⟨pow⟩
instance {k : ℕ} : OfNat (Circ n) k := ⟨const k⟩
instance : Neg (Circ n) := ⟨fun a => sub (const 0) a⟩
instance : IntCast (Circ n) := ⟨const⟩

/-- Evaluation in a commutative ring. -/
def eval {R : Type*} [CommRing R] (ρ : Fin n → R) : Circ n → R
  | var i => ρ i
  | const z => (z : R)
  | add a b => a.eval ρ + b.eval ρ
  | sub a b => a.eval ρ - b.eval ρ
  | mul a b => a.eval ρ * b.eval ρ
  | pow a k => a.eval ρ ^ k

section evalLemmas
variable {R : Type*} [CommRing R] (ρ : Fin n → R) (a b : Circ n)
@[simp] theorem eval_var (i : Fin n) : (var i).eval ρ = ρ i := rfl
@[simp] theorem eval_const (z : ℤ) : (const z : Circ n).eval ρ = z := rfl
@[simp] theorem eval_add' : (a + b).eval ρ = a.eval ρ + b.eval ρ := rfl
@[simp] theorem eval_sub' : (a - b).eval ρ = a.eval ρ - b.eval ρ := rfl
@[simp] theorem eval_mul' : (a * b).eval ρ = a.eval ρ * b.eval ρ := rfl
@[simp] theorem eval_pow' (k : ℕ) : (a ^ k).eval ρ = a.eval ρ ^ k := rfl
@[simp] theorem eval_neg' : (-a).eval ρ = -a.eval ρ := by
  change ((0 : ℤ) : R) - a.eval ρ = _; simp
@[simp] theorem eval_ofNat (k : ℕ) [k.AtLeastTwo] : (no_index (OfNat.ofNat k : Circ n)).eval ρ = OfNat.ofNat k := by
  change ((k : ℤ) : R) = _; simp; rfl
@[simp] theorem eval_zero' : (0 : Circ n).eval ρ = 0 := by change ((0 : ℤ) : R) = _; simp
@[simp] theorem eval_one' : (1 : Circ n).eval ρ = 1 := by change ((1 : ℤ) : R) = _; simp
@[simp] theorem eval_intCast (z : ℤ) : (z : Circ n).eval ρ = z := rfl
end evalLemmas

/-- The polynomial a circuit computes. -/
noncomputable def toPoly : Circ n → MvPolynomial (Fin n) ℤ
  | var i => X i
  | const z => C z
  | add a b => a.toPoly + b.toPoly
  | sub a b => a.toPoly - b.toPoly
  | mul a b => a.toPoly * b.toPoly
  | pow a k => a.toPoly ^ k

theorem eval_eq_aeval {R : Type*} [CommRing R] (ρ : Fin n → R) (c : Circ n) :
    c.eval ρ = MvPolynomial.eval₂ (Int.castRingHom R) ρ c.toPoly := by
  induction c with
  | var i => simp [eval, toPoly]
  | const z => show (z : R) = eval₂ _ ρ (C z); rw [eval₂_C]; rfl
  | add a b ha hb => simp [eval, toPoly, ha, hb]
  | sub a b ha hb => simp [eval, toPoly, ha, hb]
  | mul a b ha hb => simp [eval, toPoly, ha, hb]
  | pow a k ha => simp [eval, toPoly, ha]

theorem eval_eq_eval (ρ : Fin n → ℤ) (c : Circ n) : c.eval ρ = MvPolynomial.eval ρ c.toPoly := by
  rw [eval_eq_aeval]; rfl

/-! ### Syntactic bounds -/

/-- A bound on the degree in the variable `j`. -/
def deg (j : Fin n) : Circ n → ℕ
  | var i => if j = i then 1 else 0
  | const _ => 0
  | add a b => max (a.deg j) (b.deg j)
  | sub a b => max (a.deg j) (b.deg j)
  | mul a b => a.deg j + b.deg j
  | pow a k => k * a.deg j

theorem degreeOf_le (j : Fin n) (c : Circ n) : degreeOf j c.toPoly ≤ c.deg j := by
  induction c with
  | var i => simp [toPoly, deg, degreeOf_X]
  | const z => simp only [toPoly, deg]; exact (degreeOf_C _ _).le
  | add a b ha hb => exact (degreeOf_add_le _ _ _).trans (max_le_max ha hb)
  | sub a b ha hb => exact (degreeOf_sub_le _ _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact (degreeOf_mul_le _ _ _).trans (add_le_add ha hb)
  | pow a k ha => exact (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ ha)

/-- The same circuit with every constant and every subtraction made positive.  Its polynomial
dominates the original coefficientwise. -/
def abs : Circ n → Circ n
  | var i => var i
  | const z => const |z|
  | add a b => add a.abs b.abs
  | sub a b => add a.abs b.abs
  | mul a b => mul a.abs b.abs
  | pow a k => pow a.abs k

/-- Coefficientwise domination. -/
def Dom (P Q : MvPolynomial (Fin n) ℤ) : Prop := ∀ m, |P.coeff m| ≤ Q.coeff m

theorem Dom.mul {P Q P' Q' : MvPolynomial (Fin n) ℤ} (h : Dom P P') (h' : Dom Q Q') :
    Dom (P * Q) (P' * Q') := by
  intro m
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h _) (h' _) (abs_nonneg _) ((abs_nonneg _).trans (h _))

theorem Dom.pow {P P' : MvPolynomial (Fin n) ℤ} (h : Dom P P') (k : ℕ) : Dom (P ^ k) (P' ^ k) := by
  induction k with
  | zero => intro m; simp only [pow_zero, coeff_one]; split_ifs <;> simp
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem dom (c : Circ n) : Dom c.toPoly c.abs.toPoly := by
  induction c with
  | var i => intro m; simp only [toPoly, abs, coeff_X]; split_ifs <;> simp
  | const z => intro m; simp only [toPoly, abs, coeff_C]; split_ifs <;> simp
  | add a b ha hb =>
    intro m; change |a.toPoly.coeff m + b.toPoly.coeff m| ≤ a.abs.toPoly.coeff m + b.abs.toPoly.coeff m
    exact (abs_add_le _ _).trans (add_le_add (ha m) (hb m))
  | sub a b ha hb =>
    intro m; change |a.toPoly.coeff m - b.toPoly.coeff m| ≤ a.abs.toPoly.coeff m + b.abs.toPoly.coeff m
    exact (abs_sub _ _).trans (add_le_add (ha m) (hb m))
  | mul a b ha hb => exact ha.mul hb
  | pow a k ha => exact ha.pow k

theorem coeff_le_eval_one {Q : MvPolynomial (Fin n) ℤ} (hQ : ∀ m, 0 ≤ Q.coeff m) (m : Fin n →₀ ℕ) :
    Q.coeff m ≤ MvPolynomial.eval (fun _ => 1) Q := by
  rw [MvPolynomial.eval_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  by_cases hm : m ∈ Q.support
  · exact Finset.single_le_sum (fun i _ => hQ i) hm
  · rw [notMem_support_iff.mp hm]; exact Finset.sum_nonneg fun i _ => hQ i

/-- Every coefficient is bounded by the value of the positive circuit at `1`. -/
theorem abs_coeff_le (c : Circ n) (m : Fin n →₀ ℕ) :
    |c.toPoly.coeff m| ≤ c.abs.eval (fun _ => (1 : ℤ)) := by
  rw [eval_eq_eval]
  exact (c.dom m).trans
    (coeff_le_eval_one (fun m' => (abs_nonneg _).trans (c.dom m')) m)

end Circ

/-! ### The Kronecker point and the digit argument -/

/-- The number of base-`X` digits used by degree bounds `D`. -/
def W : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 1
  | _ + 1, D => (D 0 + 1) * W (Fin.tail D)

/-- The Kronecker point: variable `0` carries the largest weight. -/
def kpt (X : ℕ) : {n : ℕ} → (Fin n → ℕ) → Fin n → ℤ
  | 0, _ => Fin.elim0
  | _ + 1, D => Fin.cons ((X ^ W (Fin.tail D) : ℕ) : ℤ) (kpt X (Fin.tail D))

theorem eval_fin_zero (x : Fin 0 → ℤ) (P : MvPolynomial (Fin 0) ℤ) : MvPolynomial.eval x P = P.coeff 0 := by
  rw [MvPolynomial.eval_eq']
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact Finset.sum_eq_single 0 (fun b _ hb => absurd (Subsingleton.elim b 0) hb)
    (fun h => notMem_support_iff.mp h)

/-- Digits below the base vanish when the expansion does. -/
theorem digits_eq_zero (Y : ℤ) (hY : 0 < Y) : ∀ (N : ℕ) (c : ℕ → ℤ), (∀ j < N, |c j| < Y) →
    ∑ j ∈ Finset.range N, c j * Y ^ j = 0 → ∀ j < N, c j = 0
  | 0, _, _, _ => fun j hj => absurd hj (Nat.not_lt_zero j)
  | N + 1, c, hc, hs => by
    rw [Finset.sum_range_succ'] at hs
    simp only [pow_succ, pow_zero, mul_one] at hs
    have hfac : ∑ j ∈ Finset.range N, c (j + 1) * (Y ^ j * Y) = Y * ∑ j ∈ Finset.range N, c (j + 1) * Y ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfac] at hs
    have hc0 : c 0 = 0 :=
      Int.eq_zero_of_abs_lt_dvd ⟨-(∑ j ∈ Finset.range N, c (j + 1) * Y ^ j), by linarith⟩ (hc 0 (by omega))
    have hrest : ∑ j ∈ Finset.range N, c (j + 1) * Y ^ j = 0 := by
      rw [hc0, add_zero] at hs
      exact (mul_eq_zero.mp hs).resolve_left hY.ne'
    intro j hj
    cases j with
    | zero => exact hc0
    | succ j => exact digits_eq_zero Y hY N (fun j => c (j + 1)) (fun j hj => hc _ (by omega)) hrest j (by omega)

/-- The value at the Kronecker point is bounded by the coefficients. -/
theorem abs_eval_kpt_le (X : ℕ) (hX : 1 ≤ X) (M : ℤ) : ∀ {n : ℕ} (D : Fin n → ℕ) (P : MvPolynomial (Fin n) ℤ),
    (∀ m, |P.coeff m| ≤ M) → (∀ i, degreeOf i P ≤ D i) →
    |MvPolynomial.eval (kpt X D) P| * ((X : ℤ) - 1) ≤ M * ((X : ℤ) ^ W D - 1)
  | 0, D, P, hP, _ => by
    rw [eval_fin_zero]
    simp only [W, pow_one]
    exact mul_le_mul_of_nonneg_right (hP 0) (by simp [hX])
  | n + 1, D, P, hP, hD => by
    set Y : ℤ := (X : ℤ) ^ W (Fin.tail D) with hY
    have hY1 : 1 ≤ Y := one_le_pow₀ (by exact_mod_cast hX)
    set Q := finSuccEquiv ℤ n P
    have hN : (Q.map (MvPolynomial.eval (kpt X (Fin.tail D)))).natDegree < D 0 + 1 :=
      lt_of_le_of_lt ((Polynomial.natDegree_map_le).trans (by rw [natDegree_finSuccEquiv]; exact hD 0))
        (Nat.lt_succ_self _)
    simp only [kpt]
    rw [eval_eq_eval_mv_eval', Nat.cast_pow, ← hY, Polynomial.eval_eq_sum_range' hN]
    simp only [Polynomial.coeff_map]
    have hc : ∀ j, |MvPolynomial.eval (kpt X (Fin.tail D)) (Q.coeff j)| * ((X : ℤ) - 1) ≤ M * (Y - 1) :=
      fun j => abs_eval_kpt_le X hX M (Fin.tail D) (Q.coeff j)
        (fun m => by rw [finSuccEquiv_coeff_coeff]; exact hP _)
        (fun i => (degreeOf_coeff_finSuccEquiv P i j).trans (hD i.succ))
    have hX0 : (0 : ℤ) ≤ (X : ℤ) - 1 := by simp [hX]
    calc |∑ j ∈ Finset.range (D 0 + 1), MvPolynomial.eval (kpt X (Fin.tail D)) (Q.coeff j) * Y ^ j| * ((X : ℤ) - 1)
        ≤ (∑ j ∈ Finset.range (D 0 + 1), |MvPolynomial.eval (kpt X (Fin.tail D)) (Q.coeff j)| * Y ^ j) * ((X : ℤ) - 1) := by
          refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) hX0
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg (show (0 : ℤ) ≤ Y by linarith) _)]
      _ = ∑ j ∈ Finset.range (D 0 + 1), (|MvPolynomial.eval (kpt X (Fin.tail D)) (Q.coeff j)| * ((X : ℤ) - 1)) * Y ^ j := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.range (D 0 + 1), M * (Y - 1) * Y ^ j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (pow_nonneg (by linarith) _)
      _ = M * ((∑ j ∈ Finset.range (D 0 + 1), Y ^ j) * (Y - 1)) := by
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = M * ((X : ℤ) ^ W D - 1) := by
          rw [geom_sum_mul, hY, ← pow_mul]; simp only [W]; rw [mul_comm (D 0 + 1)]

/-- **Kronecker's criterion.** Bounded coefficients and degrees, and a zero at the Kronecker point,
force the zero polynomial. -/
theorem eq_zero_of_eval_kpt (X : ℕ) (hX : 2 ≤ X) (M : ℤ) (hM : M < X) : ∀ {n : ℕ} (D : Fin n → ℕ)
    (P : MvPolynomial (Fin n) ℤ), (∀ m, |P.coeff m| ≤ M) → (∀ i, degreeOf i P ≤ D i) →
    MvPolynomial.eval (kpt X D) P = 0 → P = 0
  | 0, D, P, _, _, h0 => by
    rw [eval_fin_zero] at h0
    ext m
    rw [Subsingleton.elim m 0, h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  | n + 1, D, P, hP, hD, h0 => by
    set Y : ℤ := (X : ℤ) ^ W (Fin.tail D) with hY
    have hY1 : 1 ≤ Y := one_le_pow₀ (by exact_mod_cast (show 1 ≤ X by omega))
    set Q := finSuccEquiv ℤ n P
    have hN : (Q.map (MvPolynomial.eval (kpt X (Fin.tail D)))).natDegree < D 0 + 1 :=
      lt_of_le_of_lt ((Polynomial.natDegree_map_le).trans (by rw [natDegree_finSuccEquiv]; exact hD 0))
        (Nat.lt_succ_self _)
    simp only [kpt] at h0
    rw [eval_eq_eval_mv_eval', Nat.cast_pow, ← hY, Polynomial.eval_eq_sum_range' hN] at h0
    simp only [Polynomial.coeff_map] at h0
    have hPj : ∀ j, ∀ m, |(Q.coeff j).coeff m| ≤ M := fun j m => by rw [finSuccEquiv_coeff_coeff]; exact hP _
    have hDj : ∀ j, ∀ i, degreeOf i (Q.coeff j) ≤ Fin.tail D i :=
      fun j i => (degreeOf_coeff_finSuccEquiv P i j).trans (hD i.succ)
    have hX2 : (2 : ℤ) ≤ X := by exact_mod_cast hX
    have hX1 : (0 : ℤ) < (X : ℤ) - 1 := by linarith
    have hsmall : ∀ j < D 0 + 1, |MvPolynomial.eval (kpt X (Fin.tail D)) (Q.coeff j)| < Y := by
      intro j _
      have hb := abs_eval_kpt_le X (by omega) M (Fin.tail D) (Q.coeff j) (hPj j) (hDj j)
      rw [← hY] at hb
      have : M * (Y - 1) ≤ ((X : ℤ) - 1) * (Y - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      by_contra hc
      push Not at hc
      nlinarith
    have hzero := digits_eq_zero Y (by linarith) (D 0 + 1) _ hsmall h0
    have hQ : Q = 0 := by
      ext1 j
      rw [Polynomial.coeff_zero]
      by_cases hj : j < D 0 + 1
      · exact eq_zero_of_eval_kpt X hX M hM (Fin.tail D) _ (hPj j) (hDj j) (hzero j hj)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_finSuccEquiv]; exact lt_of_le_of_lt (hD 0) (by omega))
    exact (finSuccEquiv ℤ n).injective (hQ.trans (map_zero _).symm)

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Kronecker

end

section

/-!
# Kronecker evaluation with sparse outer variables

The Kronecker criterion needs the value of a circuit at `xᵢ = X ^ wᵢ`.  When some variables carry
huge weights, that integer is too large to form, although the polynomial itself is sparse in those
variables.  Here the first `ns` variables stay symbolic: the value is kept as a sparse expansion
`∑ cₖ Yᵏ` in `Y = X ^ Wd`, whose coefficients are integers in the remaining (dense) variables.
All coefficients vanishing implies the value vanishes, so `Circ.checkSparse` is sound by the
Kronecker criterion.

The list operations are written with recursors, which the kernel reduces directly.
-/

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Kronecker

noncomputable section

/-- A sparse expansion `∑ cₖ Yᵏ`, kept sorted by `k` with no zero coefficients. -/
inductive SP where
  | nil
  | cons (k : ℕ) (c : ℤ) (rest : SP)

namespace SP

/-- `true` exactly for `0`. -/
def isZero (c : ℤ) : Bool := Int.rec (fun n => Nat.beq n 0) (fun _ => false) c

theorem isZero_iff (c : ℤ) : isZero c = true ↔ c = 0 := by
  cases c with
  | ofNat n => simp [isZero]
  | negSucc n => simp [isZero]

/-- Merge `(k, c) :: p` into `q`, where `rec` merges `p`. -/
def addAux (k : ℕ) (c : ℤ) (p : SP) (rec : SP → SP) (q : SP) : SP :=
  SP.rec (motive := fun _ => SP) (cons k c p)
    (fun k₂ c₂ q' ih =>
      cond (Nat.blt k k₂) (cons k c (rec (cons k₂ c₂ q')))
        (cond (Nat.blt k₂ k) (cons k₂ c₂ ih)
          (cond (isZero (c + c₂)) (rec q') (cons k (c + c₂) (rec q')))))
    q

/-- Sum of two expansions. -/
def add (p : SP) : SP → SP :=
  SP.rec (motive := fun _ => SP → SP) (fun q => q) (fun k c p' ih => addAux k c p' ih) p

/-- Multiplication by `c Yᵏ`. -/
def scale (k : ℕ) (c : ℤ) (q : SP) : SP :=
  SP.rec (motive := fun _ => SP) nil (fun k' c' _ ih => cons (k + k') (c * c') ih) q

/-- Sum adjacent pairs of a list of expansions. -/
def pairUp : List SP → List SP
  | x :: y :: rest => add x y :: pairUp rest
  | l => l

/-- Sum a list by repeated pairing (at most `2 ^ fuel` entries are needed). -/
def mergeAll : ℕ → List SP → SP
  | _, [] => nil
  | _, [x] => x
  | 0, l => l.foldr add nil
  | k + 1, l => mergeAll k (pairUp l)

/-- The rows `cₖ Yᵏ · q` of a product. -/
def rows (p q : SP) : List SP :=
  SP.rec (motive := fun _ => List SP) [] (fun k c _ ih => scale k c q :: ih) p

/-- Product, summing the rows by divide and conquer. -/
def mul (p q : SP) : SP := mergeAll 64 (rows p q)

def neg (p : SP) : SP := scale 0 (-1) p

def pow (p : SP) (k : ℕ) : SP :=
  Nat.rec (motive := fun _ => SP) (cons 0 1 nil) (fun _ ih => mul ih p) k

/-- Every coefficient vanishes. -/
def allZero (p : SP) : Bool :=
  SP.rec (motive := fun _ => Bool) true (fun _ c _ ih => isZero c && ih) p

def eval (Y : ℤ) : SP → ℤ
  | nil => 0
  | cons k c p => c * Y ^ k + eval Y p

variable (Y : ℤ)

theorem blt_false {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  have : ¬ a < b := fun hab => by rw [← Nat.blt_eq, h] at hab; exact Bool.false_ne_true hab
  omega

theorem eval_add (p q : SP) : eval Y (add p q) = eval Y p + eval Y q := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons k c p ih =>
    change eval Y (addAux k c p (add p) q) = _
    induction q with
    | nil => simp [addAux, eval]
    | cons k₂ c₂ q ihq =>
      change eval Y (cond (Nat.blt k k₂) (cons k c (add p (cons k₂ c₂ q)))
        (cond (Nat.blt k₂ k) (cons k₂ c₂ (addAux k c p (add p) q))
          (cond (isZero (c + c₂)) (add p q) (cons k (c + c₂) (add p q))))) = _
      cases h₁ : Nat.blt k k₂
      · cases h₂ : Nat.blt k₂ k
        · have hk : k = k₂ := le_antisymm (blt_false h₂) (blt_false h₁)
          subst hk
          cases h₃ : isZero (c + c₂)
          · simp only [Bool.cond_false, eval, ih]; ring
          · have := (isZero_iff _).1 h₃
            simp only [Bool.cond_true, Bool.cond_false, eval, ih]
            linear_combination (-(Y ^ k)) * this
        · simp only [Bool.cond_false, Bool.cond_true, eval] at ihq ⊢
          rw [ihq]; ring
      · simp only [Bool.cond_true, eval, ih]; ring

theorem eval_scale (k : ℕ) (c : ℤ) (q : SP) : eval Y (scale k c q) = c * Y ^ k * eval Y q := by
  induction q with
  | nil => simp [scale, eval]
  | cons k' c' q ih =>
    change (c * c') * Y ^ (k + k') + eval Y (scale k c q) = _
    rw [ih, eval, pow_add]; ring

theorem eval_pairUp (l : List SP) : ((pairUp l).map (eval Y)).sum = (l.map (eval Y)).sum := by
  induction l using pairUp.induct with
  | case1 x y rest ih => simp only [pairUp, List.map_cons, List.sum_cons, eval_add, ih]; ring
  | case2 l h => rw [pairUp]; exact h

theorem eval_foldr (l : List SP) : eval Y (l.foldr add nil) = (l.map (eval Y)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldr_cons, eval_add, ih, List.map_cons, List.sum_cons]

theorem eval_mergeAll (k : ℕ) (l : List SP) : eval Y (mergeAll k l) = (l.map (eval Y)).sum := by
  induction k, l using mergeAll.induct with
  | case1 => simp [mergeAll, eval]
  | case2 _ x => simp [mergeAll]
  | case3 l h1 h2 => rw [mergeAll, eval_foldr] <;> assumption
  | case4 k l h1 h2 ih => rw [mergeAll, ih, eval_pairUp] <;> assumption

theorem eval_mul (p q : SP) : eval Y (mul p q) = eval Y p * eval Y q := by
  rw [mul, eval_mergeAll]
  induction p with
  | nil => simp [rows, eval]
  | cons k c p ih =>
    change ((scale k c q :: rows p q).map (eval Y)).sum = _
    rw [List.map_cons, List.sum_cons, ih, eval_scale, eval]; ring

theorem eval_neg (p : SP) : eval Y (neg p) = -eval Y p := by
  rw [neg, eval_scale]; ring

theorem eval_pow (p : SP) (k : ℕ) : eval Y (pow p k) = eval Y p ^ k := by
  induction k with
  | zero => simp [pow, eval]
  | succ k ih => change eval Y (mul (pow p k) p) = _; rw [eval_mul, ih, pow_succ]

theorem eval_eq_zero_of_allZero {p : SP} (h : allZero p = true) : eval Y p = 0 := by
  induction p with
  | nil => rfl
  | cons k c p ih =>
    change (isZero c && allZero p) = true at h
    rw [Bool.and_eq_true, isZero_iff] at h
    rw [eval, h.1, ih h.2]; ring

end SP

/-! ### Splitting the Kronecker weights -/

/-- Weight of the first `ns` variables (the sparse block). -/
def Ws : {n : ℕ} → (Fin n → ℕ) → ℕ → ℕ
  | 0, _, _ => 1
  | _ + 1, _, 0 => 1
  | _ + 1, D, ns + 1 => (D 0 + 1) * Ws (Fin.tail D) ns

/-- Weight of the variables after the first `ns` (the dense block). -/
def Wd : {n : ℕ} → (Fin n → ℕ) → ℕ → ℕ
  | 0, _, _ => 1
  | _ + 1, D, 0 => W D
  | _ + 1, D, ns + 1 => Wd (Fin.tail D) ns

/-- The exponent of `Y = X ^ Wd` carried by a sparse variable. -/
def key : {n : ℕ} → (Fin n → ℕ) → ℕ → Fin n → ℕ
  | 0, _, _ => Fin.elim0
  | _ + 1, _, 0 => fun _ => 0
  | _ + 1, D, ns + 1 => Fin.cons (Ws (Fin.tail D) ns) (key (Fin.tail D) ns)

theorem W_eq : ∀ {n : ℕ} (D : Fin n → ℕ) (ns : ℕ), ns ≤ n → W D = Ws D ns * Wd D ns
  | 0, _, _, _ => rfl
  | _ + 1, D, 0, _ => by simp [Ws, Wd]
  | _ + 1, D, ns + 1, h => by
    simp only [W, Ws, Wd]
    rw [W_eq (Fin.tail D) ns (by omega), mul_assoc]

theorem kpt_sparse (X : ℕ) : ∀ {n : ℕ} (D : Fin n → ℕ) (ns : ℕ), ns ≤ n → ∀ i : Fin n, i.val < ns →
    kpt X D i = ((X : ℤ) ^ Wd D ns) ^ key D ns i
  | 0, _, _, _, i, _ => i.elim0
  | _ + 1, _, 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, D, ns + 1, h, i, hi => by
    induction i using Fin.cases with
    | zero =>
      simp only [kpt, key, Wd, Fin.cons_zero, Nat.cast_pow]
      rw [← pow_mul, mul_comm, ← W_eq (Fin.tail D) ns (by omega)]
    | succ j =>
      simp only [kpt, key, Wd, Fin.cons_succ]
      exact kpt_sparse X (Fin.tail D) ns (by omega) j (by simpa using hi)

namespace Circ

variable {n : ℕ}

/-- Hybrid evaluation: variable `i` becomes `Y ^ key i` if sparse, the integer `dval i` if dense. -/
def hyb (key : Fin n → ℕ) (dval : Fin n → ℤ) (sparse : Fin n → Bool) : Circ n → SP
  | var i => cond (sparse i) (.cons (key i) 1 .nil)
      (cond (SP.isZero (dval i)) .nil (.cons 0 (dval i) .nil))
  | const z => cond (SP.isZero z) .nil (.cons 0 z .nil)
  | add a b => SP.add (a.hyb key dval sparse) (b.hyb key dval sparse)
  | sub a b => SP.add (a.hyb key dval sparse) (SP.neg (b.hyb key dval sparse))
  | mul a b => SP.mul (a.hyb key dval sparse) (b.hyb key dval sparse)
  | pow a k => SP.pow (a.hyb key dval sparse) k

theorem eval_hyb (Y : ℤ) (key : Fin n → ℕ) (dval : Fin n → ℤ) (sparse : Fin n → Bool) (c : Circ n) :
    SP.eval Y (c.hyb key dval sparse) = c.eval (fun i => cond (sparse i) (Y ^ key i) (dval i)) := by
  induction c with
  | var i =>
    simp only [hyb, eval]
    cases sparse i
    · cases h : SP.isZero (dval i)
      · simp [SP.eval]
      · simp [SP.eval, (SP.isZero_iff _).1 h]
    · simp [SP.eval]
  | const z =>
    simp only [hyb, eval]
    cases h : SP.isZero z
    · simp [SP.eval]
    · simp [SP.eval, (SP.isZero_iff _).1 h]
  | add a b ha hb => simp only [hyb, eval, SP.eval_add, ha, hb]
  | sub a b ha hb => simp only [hyb, eval, SP.eval_add, SP.eval_neg, ha, hb]; ring
  | mul a b ha hb => simp only [hyb, eval, SP.eval_mul, ha, hb]
  | pow a k ha => simp only [hyb, eval, SP.eval_pow, ha]

/-- The kernel-decided test: a positive exponent `K`, the degree bounds `D`, the coefficient bound
`2 ^ K`, and every coefficient of the hybrid value vanishing, with the first `ns` variables sparse. -/
def checkSparse (c : Circ n) (D : Fin n → ℕ) (K ns : ℕ) : Bool :=
  decide (1 ≤ K) && decide (ns ≤ n) && (List.finRange n).all (fun i => decide (c.deg i ≤ D i)) &&
    decide (c.abs.eval (fun _ => (1 : ℤ)) < 2 ^ K) &&
    SP.allZero (c.hyb (key D ns) (kpt (2 ^ K) D) (fun i => Nat.blt i.val ns))

theorem toPoly_eq_zero_of_checkSparse {c : Circ n} {D : Fin n → ℕ} {K ns : ℕ}
    (h : c.checkSparse D K ns = true) : c.toPoly = 0 := by
  simp only [checkSparse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  obtain ⟨⟨⟨⟨hK, hns⟩, hD⟩, hM⟩, h0⟩ := h
  refine eq_zero_of_eval_kpt (2 ^ K) ?_ _ (by exact_mod_cast hM) D c.toPoly (c.abs_coeff_le)
    (fun i => (c.degreeOf_le i).trans (hD i)) ?_
  · calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  · rw [← eval_eq_eval]
    have hpt : (fun i => cond (Nat.blt i.val ns) ((((2 ^ K : ℕ) : ℤ) ^ Wd D ns) ^ key D ns i)
        (kpt (2 ^ K) D i)) = kpt (2 ^ K) D := by
      funext i
      cases hi : Nat.blt i.val ns
      · rfl
      · exact (kpt_sparse (2 ^ K) D ns hns i (by rw [← Nat.blt_eq]; exact hi)).symm
    rw [← hpt, ← eval_hyb]
    exact SP.eval_eq_zero_of_allZero _ h0

/-- **Soundness** of the sparse test. -/
theorem eval_eq_zero_of_checkSparse {c : Circ n} {D : Fin n → ℕ} {K ns : ℕ}
    (h : c.checkSparse D K ns = true) {R : Type*} [CommRing R] (ρ : Fin n → R) : c.eval ρ = 0 := by
  rw [eval_eq_aeval, toPoly_eq_zero_of_checkSparse h, MvPolynomial.eval₂_zero]

/-- The exponent `K` for which `2 ^ K` exceeds the coefficient bound. -/
def bits (c : Circ n) : ℕ := Nat.log2 (c.abs.eval (fun _ => (1 : ℤ))).toNat + 1

/-- `checkSparse` with the bounds read off the circuit itself. -/
def valid (c : Circ n) (ns : ℕ) : Bool := c.checkSparse (fun i => c.deg i) c.bits ns

theorem eval_eq_zero_of_valid {c : Circ n} {ns : ℕ} (h : c.valid ns = true)
    {R : Type*} [CommRing R] (ρ : Fin n → R) : c.eval ρ = 0 :=
  eval_eq_zero_of_checkSparse h ρ

end Circ

end

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Kronecker

end

section

/-!
# Rational expressions over a factor table, with one quadratic element

A context fixes integer polynomial circuits `f k` (the permitted denominators) and a relation
`z² = A z + B` with `A`, `B` fractions.  A `Frac` is `num / ∏ f k ^ den k`; a `QF` is
`x₀ + x₁ z` with `x₀`, `x₁` fractions.  The operations build circuits, and `val` evaluates in a
field.  Each operation commutes with `val` when the factors do not vanish and `z` satisfies its
relation.  So an identity among such expressions holds once the two numerator circuits of
their difference pass `Circ.valid`.
-/

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Kronecker

noncomputable section

open Circ

variable {n m : ℕ}

/-- The factor table and the relation `z² = A z + B`. -/
structure Ctx (n m : ℕ) where
  f : Fin m → Circ n
  A : Circ n × (Fin m → ℕ)
  B : Circ n × (Fin m → ℕ)

/-- The fraction `num / ∏ f k ^ den k`. -/
structure Frac (C : Ctx n m) where
  num : Circ n
  den : Fin m → ℕ

/-- Multiply a circuit by `∏ f k ^ d k`, skipping trivial factors. -/
def Ctx.scale (C : Ctx n m) (c : Circ n) (d : Fin m → ℕ) : Circ n :=
  (List.finRange m).foldl
    (fun acc k => cond (Nat.beq (d k) 0) acc (cond (Nat.beq (d k) 1) (acc * C.f k) (acc * C.f k ^ d k))) c

namespace Frac

variable {C : Ctx n m}

def ofCirc (c : Circ n) : Frac C := ⟨c, fun _ => 0⟩

instance : Coe (Circ n) (Frac C) := ⟨ofCirc⟩

def add (x y : Frac C) : Frac C :=
  let E := fun k => max (x.den k) (y.den k)
  ⟨C.scale x.num (fun k => E k - x.den k) + C.scale y.num (fun k => E k - y.den k), E⟩

def sub (x y : Frac C) : Frac C :=
  let E := fun k => max (x.den k) (y.den k)
  ⟨C.scale x.num (fun k => E k - x.den k) - C.scale y.num (fun k => E k - y.den k), E⟩

def mul (x y : Frac C) : Frac C := ⟨x.num * y.num, fun k => x.den k + y.den k⟩

def neg (x : Frac C) : Frac C := ⟨-x.num, x.den⟩

/-- `1 / f k`. -/
def inv (C : Ctx n m) (k : Fin m) : Frac C := ⟨1, fun j => cond (Nat.beq j.val k.val) 1 0⟩

instance : Add (Frac C) := ⟨add⟩
instance : Sub (Frac C) := ⟨sub⟩
instance : Mul (Frac C) := ⟨mul⟩
instance : Neg (Frac C) := ⟨neg⟩
instance {k : ℕ} : OfNat (Frac C) k := ⟨ofCirc (const k)⟩

def pow (x : Frac C) : ℕ → Frac C
  | 0 => 1
  | k + 1 => pow x k * x

instance : HPow (Frac C) ℕ (Frac C) := ⟨pow⟩

/-! ### Semantics -/

variable {F : Type*} [Field F] (ρ : Fin n → F)

/-- The denominator `∏ f k ^ d k`. -/
def dval (C : Ctx n m) (d : Fin m → ℕ) : F := ∏ k, (C.f k).eval ρ ^ d k

def val (x : Frac C) : F := x.num.eval ρ / dval ρ C x.den

theorem eval_scale (c : Circ n) (d : Fin m → ℕ) :
    (C.scale c d).eval ρ = c.eval ρ * dval ρ C d := by
  have key : ∀ (l : List (Fin m)) (c : Circ n),
      (l.foldl (fun acc k => cond (Nat.beq (d k) 0) acc
        (cond (Nat.beq (d k) 1) (acc * C.f k) (acc * C.f k ^ d k))) c).eval ρ =
        c.eval ρ * (l.map fun k => (C.f k).eval ρ ^ d k).prod := by
    intro l
    induction l with
    | nil => intro c; simp
    | cons k l ih =>
      intro c
      rw [List.foldl_cons, ih, List.map_cons, List.prod_cons]
      cases h0 : Nat.beq (d k) 0
      · cases h1 : Nat.beq (d k) 1
        · simp only [Bool.cond_false, eval_mul', eval_pow']; ring
        · have : d k = 1 := Nat.eq_of_beq_eq_true h1
          simp only [Bool.cond_false, Bool.cond_true, eval_mul', this, pow_one]; ring
      · have : d k = 0 := Nat.eq_of_beq_eq_true h0
        simp [this]
  rw [Ctx.scale, key, dval, ← List.ofFn_eq_map, List.prod_ofFn]

variable {ρ}

theorem dval_ne_zero (hC : ∀ k, (C.f k).eval ρ ≠ 0) (d : Fin m → ℕ) : dval ρ C d ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hC k)

theorem dval_add (d e : Fin m → ℕ) : dval ρ C (fun k => d k + e k) = dval ρ C d * dval ρ C e := by
  simp only [dval, pow_add, Finset.prod_mul_distrib]

theorem dval_split (d e : Fin m → ℕ) (h : ∀ k, d k ≤ e k) :
    dval ρ C e = dval ρ C (fun k => e k - d k) * dval ρ C d := by
  rw [← dval_add]; congr 1; funext k; have := h k; omega

theorem val_add (hC : ∀ k, (C.f k).eval ρ ≠ 0) (x y : Frac C) : (x + y).val ρ = x.val ρ + y.val ρ := by
  change (add x y).val ρ = _
  simp only [add, val, eval_add', eval_scale]
  have e1 := dval_split (ρ := ρ) (C := C) x.den (fun k => max (x.den k) (y.den k)) (fun k => le_max_left _ _)
  have e2 := dval_split (ρ := ρ) (C := C) y.den (fun k => max (x.den k) (y.den k)) (fun k => le_max_right _ _)
  have h1 := dval_ne_zero hC (C := C) (fun k => max (x.den k) (y.den k) - x.den k)
  have h2 := dval_ne_zero hC (C := C) (fun k => max (x.den k) (y.den k) - y.den k)
  have h3 := dval_ne_zero hC (C := C) x.den
  have h4 := dval_ne_zero hC (C := C) y.den
  rw [e1] at e2 ⊢
  rw [div_add_div _ _ h3 h4, div_eq_div_iff (mul_ne_zero h1 h3) (mul_ne_zero h3 h4)]
  linear_combination (-(y.num.eval ρ) * dval ρ C x.den) * e2

theorem val_sub (hC : ∀ k, (C.f k).eval ρ ≠ 0) (x y : Frac C) : (x - y).val ρ = x.val ρ - y.val ρ := by
  change (sub x y).val ρ = _
  simp only [sub, val, eval_sub', eval_scale]
  have e1 := dval_split (ρ := ρ) (C := C) x.den (fun k => max (x.den k) (y.den k)) (fun k => le_max_left _ _)
  have e2 := dval_split (ρ := ρ) (C := C) y.den (fun k => max (x.den k) (y.den k)) (fun k => le_max_right _ _)
  have h1 := dval_ne_zero hC (C := C) (fun k => max (x.den k) (y.den k) - x.den k)
  have h3 := dval_ne_zero hC (C := C) x.den
  have h4 := dval_ne_zero hC (C := C) y.den
  rw [e1] at e2 ⊢
  rw [div_sub_div _ _ h3 h4, div_eq_div_iff (mul_ne_zero h1 h3) (mul_ne_zero h3 h4)]
  linear_combination (y.num.eval ρ * dval ρ C x.den) * e2

theorem val_mul (x y : Frac C) : (x * y).val ρ = x.val ρ * y.val ρ := by
  change (mul x y).val ρ = _
  simp only [mul, val, eval_mul', dval_add]
  rw [mul_div_mul_comm]

theorem val_neg (x : Frac C) : (-x).val ρ = -x.val ρ := by
  change (neg x).val ρ = _
  simp only [neg, val, eval_neg', neg_div]

theorem val_ofCirc (c : Circ n) : (ofCirc c : Frac C).val ρ = c.eval ρ := by
  simp [ofCirc, val, dval]

theorem val_ofNat (k : ℕ) : (OfNat.ofNat k : Frac C).val ρ = k := by
  change (ofCirc (const k) : Frac C).val ρ = _
  rw [val_ofCirc]; simp

theorem val_inv (k : Fin m) : (inv C k).val ρ = ((C.f k).eval ρ)⁻¹ := by
  simp only [inv, val, eval_one', dval]
  rw [Finset.prod_eq_single k]
  · simp [Nat.beq_refl]
  · intro j _ hj
    have : Nat.beq j.val k.val = false :=
      Bool.eq_false_iff.2 (fun h' => hj (Fin.ext (Nat.eq_of_beq_eq_true h')))
    simp [this]
  · simp

theorem val_pow (x : Frac C) (k : ℕ) : (x ^ k).val ρ = x.val ρ ^ k := by
  change (pow x k).val ρ = _
  induction k with
  | zero => change (OfNat.ofNat 1 : Frac C).val ρ = _; rw [val_ofNat]; simp
  | succ k ih => simp only [pow]; rw [val_mul, ih, pow_succ]

/-- A fraction whose numerator passes the test is zero. -/
theorem val_eq_zero {x : Frac C} {ns : ℕ} (h : x.num.valid ns = true) : x.val ρ = 0 := by
  rw [val, eval_eq_zero_of_valid h, zero_div]

end Frac

/-- `x₀ + x₁ z`. -/
structure QF (C : Ctx n m) where
  x0 : Frac C
  x1 : Frac C

namespace QF

variable {C : Ctx n m}

def ofFrac (x : Frac C) : QF C := ⟨x, 0⟩

instance : Coe (Frac C) (QF C) := ⟨ofFrac⟩

/-- The element `z`. -/
def z : QF C := ⟨0, 1⟩

def relA (C : Ctx n m) : Frac C := ⟨C.A.1, C.A.2⟩
def relB (C : Ctx n m) : Frac C := ⟨C.B.1, C.B.2⟩

instance : Add (QF C) := ⟨fun x y => ⟨x.x0 + y.x0, x.x1 + y.x1⟩⟩
instance : Sub (QF C) := ⟨fun x y => ⟨x.x0 - y.x0, x.x1 - y.x1⟩⟩
instance : Neg (QF C) := ⟨fun x => ⟨-x.x0, -x.x1⟩⟩
instance : Mul (QF C) := ⟨fun x y =>
  let t := x.x1 * y.x1
  ⟨x.x0 * y.x0 + t * relB C, x.x0 * y.x1 + x.x1 * y.x0 + t * relA C⟩⟩
instance {k : ℕ} : OfNat (QF C) k := ⟨ofFrac (OfNat.ofNat k)⟩

def pow (x : QF C) : ℕ → QF C
  | 0 => 1
  | k + 1 => pow x k * x

instance : HPow (QF C) ℕ (QF C) := ⟨pow⟩

variable {F : Type*} [Field F] (ρ : Fin n → F) (ζ : F)

def val (x : QF C) : F := x.x0.val ρ + x.x1.val ρ * ζ

/-- The hypotheses under which `val` is a homomorphism. -/
structure Good (C : Ctx n m) (ρ : Fin n → F) (ζ : F) : Prop where
  ne : ∀ k, (C.f k).eval ρ ≠ 0
  rel : ζ ^ 2 = (relA C).val ρ * ζ + (relB C).val ρ

variable {ρ ζ}

theorem val_add (h : Good C ρ ζ) (x y : QF C) : (x + y).val ρ ζ = x.val ρ ζ + y.val ρ ζ := by
  change (x.x0 + y.x0).val ρ + (x.x1 + y.x1).val ρ * ζ = _
  rw [Frac.val_add h.ne, Frac.val_add h.ne, val, val]; ring

theorem val_sub (h : Good C ρ ζ) (x y : QF C) : (x - y).val ρ ζ = x.val ρ ζ - y.val ρ ζ := by
  change (x.x0 - y.x0).val ρ + (x.x1 - y.x1).val ρ * ζ = _
  rw [Frac.val_sub h.ne, Frac.val_sub h.ne, val, val]; ring

theorem val_neg (x : QF C) : (-x).val ρ ζ = -x.val ρ ζ := by
  change (-x.x0).val ρ + (-x.x1).val ρ * ζ = _
  rw [Frac.val_neg, Frac.val_neg, val]; ring

theorem val_mul (h : Good C ρ ζ) (x y : QF C) : (x * y).val ρ ζ = x.val ρ ζ * y.val ρ ζ := by
  change (x.x0 * y.x0 + x.x1 * y.x1 * relB C).val ρ +
    (x.x0 * y.x1 + x.x1 * y.x0 + x.x1 * y.x1 * relA C).val ρ * ζ = _
  simp only [Frac.val_add h.ne, Frac.val_mul, val]
  linear_combination (-(x.x1.val ρ * y.x1.val ρ)) * h.rel

theorem val_ofFrac (x : Frac C) : (ofFrac x : QF C).val ρ ζ = x.val ρ := by
  change x.val ρ + (OfNat.ofNat 0 : Frac C).val ρ * ζ = _
  rw [Frac.val_ofNat]; simp

theorem val_z : (z : QF C).val ρ ζ = ζ := by
  change (OfNat.ofNat 0 : Frac C).val ρ + (OfNat.ofNat 1 : Frac C).val ρ * ζ = _
  rw [Frac.val_ofNat, Frac.val_ofNat]; simp

theorem val_ofNat (k : ℕ) : (OfNat.ofNat k : QF C).val ρ ζ = k := by
  change (ofFrac (OfNat.ofNat k)).val ρ ζ = _
  rw [val_ofFrac, Frac.val_ofNat]

theorem val_pow (h : Good C ρ ζ) (x : QF C) (k : ℕ) : (x ^ k).val ρ ζ = x.val ρ ζ ^ k := by
  change (pow x k).val ρ ζ = _
  induction k with
  | zero => change (OfNat.ofNat 1 : QF C).val ρ ζ = _; rw [val_ofNat]; simp
  | succ k ih => simp only [pow]; rw [val_mul h, ih, pow_succ]

/-- The test for `x = 0`: both numerators pass `Circ.valid`. -/
def valid (x : QF C) (ns : ℕ) : Bool := x.x0.num.valid ns && x.x1.num.valid ns

theorem val_eq_zero {x : QF C} {ns : ℕ} (hx : x.valid ns = true) : x.val ρ ζ = 0 := by
  simp only [valid, Bool.and_eq_true] at hx
  rw [val, Frac.val_eq_zero hx.1, Frac.val_eq_zero hx.2]; ring

end QF

end


end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Kronecker

end

section

/-!
# A faster form of the sparse test

`Circ.validR` decides the same test as `Circ.valid`, with the circuit traversals (degrees, coefficient
bound, hybrid value) written with the recursor `Circ.rec` instead of structural recursion, which the
kernel reduces much faster.  It also skips the bound comparisons of `checkSparse`, which hold by
construction.  Soundness is reduced to `toPoly_eq_zero_of_checkSparse`.
-/

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Kronecker

noncomputable section

variable {n : ℕ}

namespace Circ

/-- `deg`, by the recursor (variables compared by index). -/
def degR (j : ℕ) (c : Circ n) : ℕ :=
  Circ.rec (motive := fun _ => ℕ) (fun i => cond (Nat.beq j i.val) 1 0) (fun _ => 0)
    (fun _ _ x y => cond (Nat.ble x y) y x) (fun _ _ x y => cond (Nat.ble x y) y x)
    (fun _ _ x y => x + y) (fun _ k x => k * x) c

/-- The value of `abs` at `1`, by the recursor. -/
def absR (c : Circ n) : ℕ :=
  Circ.rec (motive := fun _ => ℕ) (fun _ => 1) (fun z => z.natAbs)
    (fun _ _ x y => x + y) (fun _ _ x y => x + y) (fun _ _ x y => x * y) (fun _ k x => x ^ k) c

/-- `hyb`, by the recursor. -/
def hybR (key : Fin n → ℕ) (dval : Fin n → ℤ) (sparse : Fin n → Bool) (c : Circ n) : SP :=
  Circ.rec (motive := fun _ => SP)
    (fun i => cond (sparse i) (.cons (key i) 1 .nil)
      (cond (SP.isZero (dval i)) .nil (.cons 0 (dval i) .nil)))
    (fun z => cond (SP.isZero z) .nil (.cons 0 z .nil))
    (fun _ _ x y => SP.add x y) (fun _ _ x y => SP.add x (SP.neg y))
    (fun _ _ x y => SP.mul x y) (fun _ k x => SP.pow x k) c

def bitsR (c : Circ n) : ℕ := Nat.log2 c.absR + 1

/-- The kernel-decided test, with the first `ns` variables sparse. -/
def validR (c : Circ n) (ns : ℕ) : Bool :=
  decide (ns ≤ n) &&
    SP.allZero (c.hybR (key (fun i => c.degR i.val) ns) (kpt (2 ^ c.bitsR) (fun i => c.degR i.val))
      (fun i => Nat.blt i.val ns))

theorem cond_ble (x y : ℕ) : cond (Nat.ble x y) y x = max x y := by
  cases h : Nat.ble x y
  · have : ¬ x ≤ y := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; exact Bool.false_ne_true h.symm
    simp only [Bool.cond_false]; omega
  · have := Nat.le_of_ble_eq_true h
    simp only [Bool.cond_true]; omega

theorem degR_eq (j : Fin n) (c : Circ n) : c.degR j.val = c.deg j := by
  induction c with
  | var i =>
    change cond (Nat.beq j.val i.val) 1 0 = _
    cases hb : Nat.beq j.val i.val
    · have : j ≠ i := fun e => by subst e; simp [Nat.beq_refl] at hb
      simp [deg, this]
    · have := Fin.ext (Nat.eq_of_beq_eq_true hb); simp [deg, this]
  | const z => rfl
  | add a b ha hb =>
    change cond (Nat.ble (a.degR j.val) (b.degR j.val)) (b.degR j.val) (a.degR j.val) = _
    rw [cond_ble, ha, hb]; rfl
  | sub a b ha hb =>
    change cond (Nat.ble (a.degR j.val) (b.degR j.val)) (b.degR j.val) (a.degR j.val) = _
    rw [cond_ble, ha, hb]; rfl
  | mul a b ha hb => change a.degR j.val + b.degR j.val = _; rw [ha, hb]; rfl
  | pow a k ha => change k * a.degR j.val = _; rw [ha]; rfl

theorem absR_eq (c : Circ n) : c.abs.eval (fun _ => (1 : ℤ)) = c.absR := by
  induction c with
  | var i => rfl
  | const z => simp [abs, absR]
  | add a b ha hb => change a.abs.eval _ + b.abs.eval _ = _; rw [ha, hb]; rfl
  | sub a b ha hb => change a.abs.eval _ + b.abs.eval _ = _; rw [ha, hb]; rfl
  | mul a b ha hb => change a.abs.eval _ * b.abs.eval _ = _; rw [ha, hb]; rfl
  | pow a k ha => change a.abs.eval _ ^ k = _; rw [ha]; rfl

theorem hybR_eq (key : Fin n → ℕ) (dval : Fin n → ℤ) (sparse : Fin n → Bool) (c : Circ n) :
    c.hybR key dval sparse = c.hyb key dval sparse := by
  induction c with
  | var i => rfl
  | const z => rfl
  | add a b ha hb => change SP.add (a.hybR _ _ _) (b.hybR _ _ _) = _; rw [ha, hb]; rfl
  | sub a b ha hb => change SP.add (a.hybR _ _ _) (SP.neg (b.hybR _ _ _)) = _; rw [ha, hb]; rfl
  | mul a b ha hb => change SP.mul (a.hybR _ _ _) (b.hybR _ _ _) = _; rw [ha, hb]; rfl
  | pow a k ha => change SP.pow (a.hybR _ _ _) k = _; rw [ha]; rfl

theorem checkSparse_of_validR {c : Circ n} {ns : ℕ} (h : c.validR ns = true) :
    c.checkSparse (fun i => c.degR i.val) c.bitsR ns = true := by
  simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h
  have hD : (fun i : Fin n => c.degR i.val) = fun i => c.deg i := funext fun i => degR_eq i c
  have hK : c.abs.eval (fun _ => (1 : ℤ)) < 2 ^ c.bitsR := by
    rw [absR_eq, bitsR]; exact_mod_cast Nat.lt_log2_self
  simp only [checkSparse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies]
  refine ⟨⟨⟨⟨by simp [bitsR], h.1⟩, fun i => (degR_eq i c).ge⟩, hK⟩, ?_⟩
  rw [← hybR_eq]; exact h.2

/-- **Soundness** of the fast test. -/
theorem eval_eq_zero_of_validR {c : Circ n} {ns : ℕ} (h : c.validR ns = true)
    {R : Type*} [CommRing R] (ρ : Fin n → R) : c.eval ρ = 0 :=
  eval_eq_zero_of_checkSparse (checkSparse_of_validR h) ρ

end Circ

/-- A fraction whose numerator passes the fast test is zero. -/
theorem Frac.val_eq_zero_of_validR {m : ℕ} {C : Ctx n m} {x : Frac C} {ns : ℕ} (h : x.num.validR ns = true)
    {F : Type*} [Field F] (ρ : Fin n → F) : x.val ρ = 0 := by
  rw [Frac.val, Circ.eval_eq_zero_of_validR h, zero_div]

end

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Kronecker

end

section

/-!
# Matched flatness: seed variables and packed polynomial data

Circuits in the seeds `a, b, c, d` (variables `0, 1, 2, 3`).  `ofCode W n code` decodes a polynomial
packed into one natural number: `n` fields of `W` bits, low field first, each holding the exponents of
`a, b, c, d` (six bits each), a sign bit and the absolute value of the coefficient.  The kernel decodes
with GMP arithmetic, splitting the sum in halves; the generated data in `FlatData.lean` is therefore never trusted, only evaluated.
-/

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1.FlatCircuits

open QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Kronecker Circ

abbrev V := Circ 4

def a : V := var 0
def b : V := var 1
def c : V := var 2
def d : V := var 3

/-- The monomial with packed exponents `e`. -/
def mono (e : ℕ) : V := a ^ (e % 64) * b ^ (e / 64 % 64) * c ^ (e / 4096 % 64) * d ^ (e / 262144 % 64)

/-- One packed term. -/
def term (t : ℕ) : V :=
  const (if t / 16777216 % 2 = 1 then -((t / 33554432 : ℕ) : ℤ) else ((t / 33554432 : ℕ) : ℤ)) *
    mono (t % 16777216)

/-- Decode `n` packed terms of width `W` as a balanced sum (`fuel` bounds the depth). -/
def ofCodeBal (W : ℕ) : ℕ → ℕ → ℕ → V
  | 0, _, _ => 0
  | fuel + 1, n, code =>
    if n = 0 then 0 else if n = 1 then term (code % 2 ^ W) else
      ofCodeBal W fuel (n / 2) (code % 2 ^ (W * (n / 2))) +
        ofCodeBal W fuel (n - n / 2) (code / 2 ^ (W * (n / 2)))

/-- Decode `n` packed terms of width `W`. -/
def ofCode (W n code : ℕ) : V := ofCodeBal W (Nat.log2 n + 2) n code

/-- The seed monomial with exponent list `[i, j, k, l]`. -/
def monoL (l : List ℕ) : V := a ^ l.getD 0 0 * b ^ l.getD 1 0 * c ^ l.getD 2 0 * d ^ l.getD 3 0

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1.FlatCircuits

end

section

/-! Generated by `lean/generators/flatness/generate.py`; checked by the kernel in `FlatCheckTable`. -/

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1.FlatCircuits

set_option maxRecDepth 100000

/-- `g` times the seed monomial `[1, 1, 1, 1]`. -/
def gP : V := ofCode 28 31
  1354987137938889780466196620843111654204843867691815041962110329157169707539027918673549114116341140391417267689314072900192660187738753556426883230541780896404299975931317657686726954004015888050713414518431749485449943910569438756146595898893061595482445582402

def gMono : List ℕ := [1, 1, 1, 1]

/-- `P0h` times the seed monomial `[1, 1, 1, 1]`. -/
def P0hP : V := ofCode 28 51
  2328528150042404833869533283031817638624873665155945794937418750884932893143283886823811105224128508996801845659650880853298918260807579948434438316873049400658962718683431971454503592281649071432879490608280141632803990218995252564580954853226431189708410872614322108426692253395362737662827462990520664700904469782974982143571938758965153974472774945211705152545383432143496657231053743699942217052063538509383710043721454325827

def P0hMono : List ℕ := [1, 1, 1, 1]

/-- `B1h` times the seed monomial `[0, 0, 2, 2]`. -/
def B1hP : V := ofCode 28 51
  2335666317027832941740758964611906104851722649766442580064462143779565839285946031476212324602654469311570170674933084851311063642101236647087447340091629745360346510154723406487168757682164271588510752576921442867156164790940760394641997076552174503302168011544562326626720045768807129049319418121473394482540552545988723328399436476855945355410657063701799016471940769121319570034136828444091236231811953873643164952202387660802

def B1hMono : List ℕ := [0, 0, 2, 2]

/-- `B2h` times the seed monomial `[2, 2, 0, 0]`. -/
def B2hP : V := ofCode 28 51
  1392744742697629810464163840810178836728854672427293984113608733105770818758814488024588371194370110691802938554681273600467016177349015508714971292349363779670703265451012233780201748506684447427446032712945583138891776300440981973584459826142014032009581515618436063358070761613331844876656829011669752365450377784399976051254930530542832253710071401574877053759360122048941282283431830319721530604845348767029453984866133610627

def B2hMono : List ℕ := [2, 2, 0, 0]

/-- `P0v` times the seed monomial `[1, 1, 1, 1]`. -/
def P0vP : V := ofCode 28 51
  2328416588514227713949843618298476775727348117834859916935877681289345796926231073172703193882266510709807062642530358644335164945560099838975724750968872938114579810084276330585397659514809453047404811828894582716930853543107846523507154748112028700841032262505644096728625865615287619481038462286943422434026607542720542271852999176659320501748341705638031994021544362627600706419053655432278552407312729056172316981235422597187

def P0vMono : List ℕ := [1, 1, 1, 1]

/-- `B1v` times the seed monomial `[0, 2, 0, 2]`. -/
def B1vP : V := ofCode 28 51
  2335554755499655809037332605228702159731214503843553422618860202115806554477074211818887019307760331042595761734409826276175508021893301540101620325618950168783443875623842007413453420108704507065806732738098458850073232638783484011151200506752731822965149705760872518362730792226435423589310085743956055839040434243749678361297621128966645094274632535657027680384535971828993880407848930540856934472985360659267485082434344059010

def B1vMono : List ℕ := [0, 2, 0, 2]

/-- `B2v` times the seed monomial `[2, 0, 2, 0]`. -/
def B2vP : V := ofCode 28 51
  1392856304225806917398798316685525733964023136625214190775988288932817337969564800374216708071419666374167372527815597190274199125124169186297006015200456620879217233706352710403631697907083201619455028172264535848791909770199989943691835188084791347813643823144292086216475087008401322345958715328263969126655698502515496589324394421221445727556539615349404812343515033984243324379475863674271662098537711989024666964346693230659

def B2vMono : List ℕ := [2, 0, 2, 0]

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1.FlatCircuits

end

section

/-!
# Matched flatness: the identities as circuits in the seeds

`FLATNESS.md` §4 and return R2 (`MinimalReconstruction/theorems/R2_flatness_cross_side`,
`proofs/COMPACT_W_CERTIFICATE.md`).  All quantities are Laurent expressions in the seeds `a, b, c, d`
(`conj a = a⁻¹`), built with `Frac` over the table `a, b, c, d, g, P₀ʰ, P̄₁ʰ, P̄₂ʰ, P₀ᵛ, P̄₁ᵛ, P̄₂ᵛ, 2, 3, 5`,
the table polynomials being the generated `gP, P0hP, …` (each a Laurent factor times a seed monomial,
checked in `FlatCheckTable`).

* `K`, `Kst`: the forced-block map `K = −E* G⁻¹` and its conjugate transpose `−G⁻¹ E`, with
  `G⁻¹ = adj G / g`.
* `Qm G iP0 iB1 i`: the third-moment matrix (4.3) of a side against its second row, split into its `z⁰`
  and `z¹` parts through the actual-side formulas of `SideFormulas`.
* Return R2's cleared form, with no table inverse: `Q⁽¹⁾ = (H₀ + g z H₁) / d_G` with `d_G = P₀ P̄₁`
  (`dG`, `H0m`, `H1m`), `U = E* adj G = −g K` (`UE`, and `UEst = adj G E = −g K*`), the pairings
  `J (V, M) = Σ V_{ac} (U M U*)_{ac}` (no conjugation, `Jp`) and the two coefficients `F0`, `F1` of the
  weighted defect `d_h d_v g² W₁₁ = F₀ + g z F₁` on the matched sheet (`z + z̄ = h`, `z z̄ = η`).  They
  are Laurent polynomials in the seeds, checked to vanish in `FlatCheckF`.
-/

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1.FlatCircuits

open QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Kronecker Circ

noncomputable section

/-- The table of permitted denominators (with no relation; the sheet is added in `C`). -/
def C0 : Ctx 4 14 :=
  ⟨![a, b, c, d, gP, P0hP, B1hP, B2hP, P0vP, B1vP, B2vP, 2, 3, 5], (0, fun _ => 0), (0, fun _ => 0)⟩

abbrev Fr := Frac C0

def fl (x : V) : Fr := Frac.ofCirc x
def ia : Fr := Frac.inv C0 0
def ib : Fr := Frac.inv C0 1
def ic : Fr := Frac.inv C0 2
def id' : Fr := Frac.inv C0 3

/-- `1 / f` for the table polynomial `fₖ = f · mono`. -/
def tinv (k : Fin 14) (mono : List ℕ) : Fr := Frac.inv C0 k * fl (monoL mono)

/-! ### Gram data and invariants -/

structure Gram {m : ℕ} (C : Ctx 4 m) where
  s : Frac C
  S : Frac C
  t : Frac C
  T : Frac C
  r : Frac C
  Q : Frac C

namespace Gram

variable {m : ℕ} {C : Ctx 4 m} (G : Gram C)

def X : Frac C := G.s * G.S
def Y : Frac C := G.t * G.T
def Z : Frac C := G.r * G.Q
def p : Frac C := G.X + G.Y + G.Z
def J : Frac C := G.s * G.r * G.T + G.S * G.Q * G.t
def g : Frac C := 27 - 3 * G.p + G.J
def eta : Frac C := 9 - G.p + G.J
def chi : Frac C := G.X * G.Y + G.X * G.Z + G.Y * G.Z - G.X * G.Y * G.Z - (G.p - 9) * (G.p - 18) +
  (G.p - 15) * G.J
def c0 : Frac C := 9 - G.Z
def c1 : Frac C := 9 - G.Y
def c2 : Frac C := 9 - G.X
def P0 : Frac C := G.r * G.s * G.s + G.Q * G.t * G.t + (3 - G.Z) * G.s * G.t
def B1 : Frac C := G.T * G.s * G.s + G.Q * G.Q * G.t + (3 - G.Y) * G.Q * G.s
def B2 : Frac C := G.S * G.t * G.t + G.r * G.r * G.s + (3 - G.X) * G.r * G.t

/-- The horizontal and vertical Gram data `6 I − E E*`, `(6 I − E* E)ᵀ` in a context whose first four
denominators are the seeds. -/
def horiz (fa fb fc fd ia ib ic id' : Frac C) : Gram C :=
  ⟨-(1 + fa + fb), -(1 + ia + ib), -(1 + fc + fd), -(1 + ic + id'), -(1 + fc * ia + fd * ib),
    -(1 + fa * ic + fb * id')⟩
def vert (fa fb fc fd ia ib ic id' : Frac C) : Gram C :=
  ⟨-(1 + fa + fc), -(1 + ia + ic), -(1 + fb + fd), -(1 + ib + id'), -(1 + fb * ia + fd * ic),
    -(1 + fa * ib + fc * id')⟩

end Gram

def fa : Fr := fl a
def fb : Fr := fl b
def fc : Fr := fl c
def fd : Fr := fl d

def H : Gram C0 := Gram.horiz fa fb fc fd ia ib ic id'
def Vg : Gram C0 := Gram.vert fa fb fc fd ia ib ic id'

/-! ### The seeds-only context, for the nonvanishing of the table polynomials -/

def CS : Ctx 4 4 := ⟨![a, b, c, d], (0, fun _ => 0), (0, fun _ => 0)⟩
def HS : Gram CS := Gram.horiz (Frac.ofCirc a) (Frac.ofCirc b) (Frac.ofCirc c) (Frac.ofCirc d)
  (Frac.inv CS 0) (Frac.inv CS 1) (Frac.inv CS 2) (Frac.inv CS 3)
def VS : Gram CS := Gram.vert (Frac.ofCirc a) (Frac.ofCirc b) (Frac.ofCirc c) (Frac.ofCirc d)
  (Frac.inv CS 0) (Frac.inv CS 1) (Frac.inv CS 2) (Frac.inv CS 3)

/-- Inverses of the table factors. -/
def ig : Fr := tinv 4 gMono
def iP0h : Fr := tinv 5 P0hMono
def iB1h : Fr := tinv 6 B1hMono
def iB2h : Fr := tinv 7 B2hMono
def iP0v : Fr := tinv 8 P0vMono
def iB1v : Fr := tinv 9 B1vMono
def iB2v : Fr := tinv 10 B2vMono

/-! ### The forced-block map -/

def E : Fin 3 → Fin 3 → Fr := ![![1, 1, 1], ![1, fa, fb], ![1, fc, fd]]
def Ec : Fin 3 → Fin 3 → Fr := ![![1, 1, 1], ![1, ia, ib], ![1, ic, id']]

/-- `G = 6 I − E E*`. -/
def Gh (i j : Fin 3) : Fr := (if i = j then 6 else 0) - (E i 0 * Ec j 0 + E i 1 * Ec j 1 + E i 2 * Ec j 2)

/-- The other two indices of `i`, in order. -/
def oth : Fin 3 → Fin 3 × Fin 3 := ![(1, 2), (0, 2), (0, 1)]


/-- `adj G` for `G = 6 I − E E*`. -/
def adjG (i j : Fin 3) : Fr :=
  let rs := oth j; let cs := oth i
  (if (i.val + j.val) % 2 = 0 then 1 else -1) * (Gh rs.1 cs.1 * Gh rs.2 cs.2 - Gh rs.1 cs.2 * Gh rs.2 cs.1)

/-- `G⁻¹ = adj G / g`. -/
def Ginv (i j : Fin 3) : Fr := adjG i j * ig

/-- `K = −E* G⁻¹`. -/
def K (a' b' : Fin 3) : Fr := -(Ec 0 a' * Ginv 0 b' + Ec 1 a' * Ginv 1 b' + Ec 2 a' * Ginv 2 b')
/-- `K* = −G⁻¹ E`. -/
def Kst (c' d' : Fin 3) : Fr := -(Ginv c' 0 * E 0 d' + Ginv c' 1 * E 1 d' + Ginv c' 2 * E 2 d')

/-! ### Third moments -/

/-- The third-moment matrix of a side with Gram data `G` against its second row, split into the
coefficients of `z⁰` (`i = 0`) and `z¹` (`i = 1`).  `iP0, iB1` are `1/P₀, 1/P̄₁` and the invariants are the
horizontal ones (they agree with the vertical ones, `FlatCheckTable`). -/
def Qm (G : Gram C0) (iP0 iB1 : Fr) (i : ℕ) : Fin 3 → Fin 3 → Fr :=
  let g := H.g; let η := H.eta; let χ := H.chi
  let U0 := (g * g + G.c1 * χ + G.c0 * G.c1 * η) * iP0 * iB1
  let U1 := g * (G.c0 - G.c1) * iP0 * iB1
  let Pi0 := (χ + G.c0 * η) * iP0
  let Pi1 := -g * iP0
  let zL10 := G.c1 * η * iB1
  let zL11 := g * iB1
  match i with
  | 0 => ![![G.S, G.S * G.S - 2 * G.s * U0, G.S * G.T - Pi0], ![3, G.S, G.T],
      ![G.r, G.S * G.r - zL10, G.S]]
  | _ => ![![0, -(2 * G.s * U1), -Pi1], ![0, 0, 0], ![0, -zL11, 0]]

/-! ### Return R2: the cleared weighted defect -/

/-- `d_G = P₀ P̄₁`. -/
def dG (G : Gram C0) : Fr := G.P0 * G.B1

/-- `d_G Qm G _ 0`: the `z⁰` part of the third moments, cleared (horizontal invariants). -/
def H0m (G : Gram C0) : Fin 3 → Fin 3 → Fr :=
  let g := H.g; let η := H.eta; let χ := H.chi; let d := dG G
  ![![G.S * d, G.S * G.S * d - 2 * G.s * (g * g + G.c1 * χ + G.c0 * G.c1 * η),
      G.S * G.T * d - (χ + G.c0 * η) * G.B1],
    ![3 * d, G.S * d, G.T * d],
    ![G.r * d, G.S * G.r * d - G.c1 * η * G.P0, G.S * d]]

/-- `d_G Qm G _ 1 / g`: the `z¹` part, cleared (the factor `g` is left out). -/
def H1m (G : Gram C0) : Fin 3 → Fin 3 → Fr :=
  ![![0, -(2 * G.s * (G.c0 - G.c1)), G.B1], ![0, 0, 0], ![0, -G.P0, 0]]

/-- `U = E* adj G = −g K`. -/
def UE (a' b' : Fin 3) : Fr := Ec 0 a' * adjG 0 b' + Ec 1 a' * adjG 1 b' + Ec 2 a' * adjG 2 b'
/-- `U* = adj G E = −g K*`. -/
def UEst (c' d' : Fin 3) : Fr := adjG c' 0 * E 0 d' + adjG c' 1 * E 1 d' + adjG c' 2 * E 2 d'

/-- `U M`. -/
def UM (M : Fin 3 → Fin 3 → Fr) (a' b' : Fin 3) : Fr := UE a' 0 * M 0 b' + UE a' 1 * M 1 b' + UE a' 2 * M 2 b'
/-- `U M U*`. -/
def UMU (M : Fin 3 → Fin 3 → Fr) (a' c' : Fin 3) : Fr :=
  UM M a' 0 * UEst 0 c' + UM M a' 1 * UEst 1 c' + UM M a' 2 * UEst 2 c'

/-- A balanced sum over the nine entries. -/
def sum9 (f : Fin 3 → Fin 3 → Fr) : Fr :=
  ((f 0 0 + f 0 1) + (f 0 2 + f 1 0)) + ((f 1 1 + f 1 2) + (f 2 0 + (f 2 1 + f 2 2)))

/-- The pairing `J (V, M) = Σ V_{ac} (U M U*)_{ac}` (no conjugation on `V`). -/
def Jp (V' M : Fin 3 → Fin 3 → Fr) : Fr := sum9 fun a' c' => V' a' c' * UMU M a' c'

/-- `F₁ = J₀₁ − J₁₀`, with `J_ij = Jp (V_i, H_j)`, `V_i = H_i(G_v)`, `H_j = H_j(G_h)`. -/
def F1 : Fr := Jp (H0m Vg) (H1m H) - Jp (H1m Vg) (H0m H)

/-- `F₀ = J₀₀ + χ J₁₀ + η g² J₁₁ − d_h d_v g² S_v S_h`. -/
def F0 : Fr :=
  Jp (H0m Vg) (H0m H) + H.chi * Jp (H1m Vg) (H0m H) + H.eta * H.g * H.g * Jp (H1m Vg) (H1m H) -
    dG H * dG Vg * H.g * H.g * Vg.S * H.S

end

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1.FlatCircuits

end

section

/-! # Matched flatness: the two cleared coefficients of `W₁₁` vanish (return R2)

`F0`, `F1` (`FlatCircuits`) are Laurent polynomials in the seeds built from the definitions, with no
generated data; the kernel decides that both are zero.  The other three weighted defects follow by
relabelling (`FlatBridge.W_zero`). -/

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1.FlatCircuits

open QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Kronecker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem F0_valid : F0.num.validR 0 = true := by decide +kernel

theorem F1_valid : F1.num.validR 0 = true := by decide +kernel

/-- The two coefficient identities of `W₁₁`. -/
theorem F_valid : F0.num.validR 0 = true ∧ F1.num.validR 0 = true := ⟨F0_valid, F1_valid⟩

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1.FlatCircuits

end

section

/-! Kernel checks in the seeds-only context: each table polynomial is its Laurent factor times its seed
monomial, and the horizontal and vertical invariants `g, η, χ` agree. -/

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1.FlatCircuits

set_option maxRecDepth 1000000

open QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Kronecker

/-- A polynomial in the seeds-only context. -/
def pl (x : V) : Frac CS := Frac.ofCirc x

theorem gP_valid : (HS.g * (pl (monoL gMono)) - pl gP).num.valid 0 = true := by decide +kernel
theorem P0hP_valid : (HS.P0 * (pl (monoL P0hMono)) - pl P0hP).num.valid 0 = true := by decide +kernel
theorem B1hP_valid : (HS.B1 * (pl (monoL B1hMono)) - pl B1hP).num.valid 0 = true := by decide +kernel
theorem B2hP_valid : (HS.B2 * (pl (monoL B2hMono)) - pl B2hP).num.valid 0 = true := by decide +kernel
theorem P0vP_valid : (VS.P0 * (pl (monoL P0vMono)) - pl P0vP).num.valid 0 = true := by decide +kernel
theorem B1vP_valid : (VS.B1 * (pl (monoL B1vMono)) - pl B1vP).num.valid 0 = true := by decide +kernel
theorem B2vP_valid : (VS.B2 * (pl (monoL B2vMono)) - pl B2vP).num.valid 0 = true := by decide +kernel
theorem g_hv_valid : (VS.g - HS.g).num.valid 0 = true := by decide +kernel
theorem eta_hv_valid : (VS.eta - HS.eta).num.valid 0 = true := by decide +kernel
theorem chi_hv_valid : (VS.chi - HS.chi).num.valid 0 = true := by decide +kernel

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.L1.FlatCircuits

end
