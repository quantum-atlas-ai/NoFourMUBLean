module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TangentGramBounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Exact rational tests for a source seed's phase enclosure to fit inside a permuted Fourier neighborhood.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Six rows and six columns in the coordinates of a released phase matrix. -/
abbrev Square (R : Type) := Fin 6 → Fin 6 → R
/-- A row-column pair indexing one of the 36 phase entries. -/
abbrev Index := Fin 6 × Fin 6

/-- Remove row means and column means, adding back the overall mean. -/
def centered {R : Type} [Field R] (x : Square R) (i j : Fin 6) : R :=
  x i j - (∑ b, x i b)/6 - (∑ a, x a j)/6 + (∑ a, ∑ b, x a b)/36

/-- The phase center, tangent and allowed normal deviation, together with explicit Fourier orbit data. -/
structure Witness where
  phases : Square ℚ
  frame : TangentGram.Frame
  radius : ℚ
  normal : ℚ
  rows : Equiv.Perm (Fin 6)
  cols : Equiv.Perm (Fin 6)
  wind : Square ℤ

/-- Integer in units of π/3 for the permuted Fourier phase and its explicit lift. -/
def Witness.lift (s : Witness) (i j : Fin 6) : ℤ :=
  (((s.rows i).val*(s.cols j).val % 6 : ℕ):ℤ) + 6*s.wind i j

/-- The lower rational endpoint for π used in the source enclosure test. -/
def piLow : ℚ := 314159265358979323846/10^20
/-- The upper rational endpoint for π used in the source enclosure test. -/
def piHigh : ℚ := 314159265358979323847/10^20

/-- Radius left for the center once the tangent motion and normal error have been spent. -/
def Witness.budget (s : Witness) : ℚ := 7/40 - ((s.frame.lam:ℚ)/s.frame.den)*s.radius - s.normal

/-- Exact squared Frobenius norm of the projected phase difference at a rational endpoint for π. -/
def Witness.square (s : Witness) (t : ℚ) : ℚ := ∑ p : Index,
  (centered s.phases p.1 p.2 - t*centered (fun i j => (s.lift i j:ℚ)) p.1 p.2 / 3)^2

/-- Rational endpoint inequalities and the released tangent Gram certificate for one concrete seed. -/
def Witness.check (s : Witness) : Bool := s.frame.check && decide
  (0 ≤ s.radius ∧ 0 ≤ s.normal ∧ 0 ≤ s.budget ∧ s.square piLow ≤ s.budget^2 ∧ s.square piHigh ≤ s.budget^2)

/-- The physical center after subtracting the integer lift of the permuted Fourier matrix. -/
noncomputable def Witness.offset (s : Witness) : Square ℝ := fun i j =>
  (s.phases i j:ℝ) - Real.pi*(s.lift i j:ℝ)/3

/-- Double centering commutes with the affine Fourier phase correction. -/
private theorem centered_affine (p k : Square ℝ) (t : ℝ) (i j : Fin 6) :
    centered (fun a b => p a b - t*k a b/3) i j =
      centered p i j - t*centered k i j/3 := by
  simp only [centered,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum]
  ring

/-- Double centering rational coordinates commutes with the real embedding. -/
private theorem cast_center (p : Square ℚ) (i j : Fin 6) :
    ((centered p i j : ℚ) : ℝ) = centered (fun a b => (p a b:ℝ)) i j := by
  simp [centered]

/-- Convex interpolation preserves an upper bound on the squared Euclidean norm. -/
private theorem convex_sum (x y : Index → ℝ) {a B : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (hx : ∑ p, (x p)^2 ≤ B) (hy : ∑ p, (y p)^2 ≤ B) :
    ∑ p, ((1-a)*x p+a*y p)^2 ≤ B := by
  calc _ ≤ ∑ p, ((1-a)*(x p)^2 + a*(y p)^2) := by
         apply Finset.sum_le_sum
         intro p _
         have hz := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hb)) (sq_nonneg (x p-y p))
         linarith only [show ((1-a)*x p+a*y p)^2 =
             (1-a)*(x p)^2 + a*(y p)^2 - a*(1-a)*(x p-y p)^2 by ring,hz]
       _ = (1-a)*(∑ p, (x p)^2) + a*(∑ p, (y p)^2) := by
         rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
       _ ≤ (1-a)*B+a*B := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb))
         (mul_le_mul_of_nonneg_left hy ha)
       _ = B := by ring

/-- The exact π endpoint tests bound the real phase center after removing the row and column gauges. -/
theorem center_bound (s : Witness) (h : s.check = true) :
    (∑ p : Index, (centered s.offset p.1 p.2)^2) ≤ (s.budget:ℝ)^2 := by
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, _, _, _, hl, hh⟩ := h
  let x := fun (t : ℝ) (p : Index) =>
    ((centered s.phases p.1 p.2 : ℚ) : ℝ) - t*((centered (fun i j => (s.lift i j:ℚ)) p.1 p.2 : ℚ) : ℝ)/3
  have value (t : ℚ) : (s.square t:ℝ) = ∑ p, (x (t:ℝ) p)^2 := by
    simp [Witness.square,x]
  have lo : (piLow:ℝ) ≤ Real.pi := by
    have := Real.pi_gt_d20
    exact le_trans (by norm_num [piLow]) this.le
  have hi : Real.pi ≤ (piHigh:ℝ) := by
    have := Real.pi_lt_d20
    exact le_trans this.le (by norm_num [piHigh])
  have gap : (0:ℝ) < (piHigh:ℝ)-(piLow:ℝ) := by norm_num [piHigh,piLow]
  let a := (Real.pi-(piLow:ℝ))/((piHigh:ℝ)-(piLow:ℝ))
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr lo) gap.le
  have hb : a ≤ 1 := (div_le_one gap).mpr (sub_le_sub_right hi _)
  have pi_eq : Real.pi = (1-a)*(piLow:ℝ)+a*(piHigh:ℝ) := by
    have e : a*((piHigh:ℝ)-(piLow:ℝ)) = Real.pi-(piLow:ℝ) := div_mul_cancel₀ _ gap.ne'
    linear_combination -e
  have lh : (s.square piLow:ℝ) ≤ (s.budget:ℝ)^2 := by exact_mod_cast hl
  have rh : (s.square piHigh:ℝ) ≤ (s.budget:ℝ)^2 := by exact_mod_cast hh
  rw [value] at lh rh
  have mix (p : Index) : centered s.offset p.1 p.2 = (1-a)*x (piLow:ℝ) p+a*x (piHigh:ℝ) p := by
    have offset_form : centered s.offset p.1 p.2 =
        ((centered s.phases p.1 p.2 : ℚ) : ℝ) -
        Real.pi * ((centered (fun i j => (s.lift i j : ℚ)) p.1 p.2 : ℚ) : ℝ) / 3 := by
      delta Witness.offset
      simpa only [cast_center, Rat.cast_intCast] using
        centered_affine (fun i j => (s.phases i j : ℝ)) (fun i j => (s.lift i j : ℝ))
          Real.pi p.1 p.2
    dsimp only [x]
    rw [offset_form, pi_eq]
    ring
  simp_rw [mix]
  exact convex_sum _ _ ha hb lh rh

#print axioms center_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``center_bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.FourierSeedReuse
