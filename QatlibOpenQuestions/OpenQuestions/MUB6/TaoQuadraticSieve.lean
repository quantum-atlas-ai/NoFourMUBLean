module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The quadratic-amplitude rejection rule of the Tao sieve
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoQuadratic

noncomputable def rot (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private theorem projected_error (w : ℂ) (h t : ℝ) (hh : |h| ≤ t) :
    |(w * (rot h - 1)).re| ≤ |w.im| * t + ‖w‖ * (t^2/2) := by
  have ht := (abs_nonneg h).trans hh
  have hsin := Real.abs_sin_le_abs (x := h) |>.trans hh
  have hcos : |Real.cos h - 1| ≤ t^2 / 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    have hsq : h^2 ≤ t^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg ht] using hh)
    linarith [Real.one_sub_sq_div_two_le_cos (x := h)]
  have eqr : (w * (rot h - 1)).re =
      w.re * (Real.cos h - 1) - w.im * Real.sin h := by
    simp [rot, Complex.mul_re]
  rw [eqr]
  calc
    _ ≤ |w.re| * |Real.cos h - 1| + |w.im| * |Real.sin h| := by
      simpa only [abs_mul] using abs_sub (w.re * (Real.cos h - 1)) (w.im * Real.sin h)
    _ ≤ ‖w‖ * (t^2/2) + |w.im| * t := add_le_add
      (mul_le_mul (Complex.abs_re_le_norm w) hcos (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hsin (abs_nonneg _))
    _ = _ := add_comm _ _

/-- All five input angles vary independently over their real intervals. The
right hand side is exactly the second test in the published 'kept_bins'. -/
theorem score_deviation (m : Fin 5 → ℂ) (hm : ∀ j, ‖m j‖ = 1) (h : Fin 5 → ℝ)
    (t : ℝ) (hh : ∀ j, |h j| ≤ t) :
    let s := 1 + ∑ j, m j
    let v := 1 + ∑ j, m j * rot (h j)
    |Complex.normSq v - Complex.normSq s| ≤
      2*t*(∑ j, |((star s) * m j).im|) + t^2*(25 + 5*‖s‖) := by
  let s : ℂ := 1 + ∑ j, m j
  let d : ℂ := ∑ j, m j * (rot (h j) - 1)
  have ht : 0 ≤ t := (abs_nonneg _).trans (hh 0)
  have hsum : 1 + (∑ j, m j * rot (h j)) = s + d := by
    simp only [s, d, mul_sub, mul_one, Finset.sum_sub_distrib]
    ring
  have hd : ‖d‖ ≤ 5*t := by
    calc
      _ ≤ ∑ j, ‖m j * (rot (h j) - 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 5, t := Finset.sum_le_sum fun j _ => by
        rw [norm_mul, hm, one_mul, rot, mul_comm]
        exact (Real.norm_exp_I_mul_ofReal_sub_one_le.trans (hh j))
      _ = _ := by simp
  have hpr : |(star s * d).re| ≤
      (∑ j, |(star s * m j).im|) * t + 5 * (‖s‖ * (t^2/2)) := by
    dsimp only [d]
    rw [Finset.mul_sum, Complex.re_sum]
    calc
      _ ≤ ∑ j, |(star s * (m j * (rot (h j) - 1))).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (|(star s * m j).im| * t + ‖s‖ * (t^2/2)) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_assoc]
        simpa only [norm_mul, norm_star, hm j, mul_one] using projected_error (star s * m j) (h j) t (hh j)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]; simp
  have hN : Complex.normSq (s + d) - Complex.normSq s =
      2 * (star s * d).re + Complex.normSq d := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.add_re, Complex.add_im]
    ring
  dsimp only
  rw [hsum]
  change |Complex.normSq (s + d) - Complex.normSq s| ≤ _
  rw [hN]
  have hd2 : Complex.normSq d ≤ (5*t)^2 := by
    rw [← Complex.sq_norm]
    gcongr
  calc
    _ ≤ 2 * |(star s * d).re| + Complex.normSq d := by
      simpa only [abs_mul, Nat.abs_ofNat, abs_of_nonneg (Complex.normSq_nonneg _)] using
        abs_add_le (2 * (star s * d).re) (Complex.normSq d)
    _ ≤ _ := by nlinarith only [hpr, hd2]

/-- A rejected closed box cannot contain phases satisfying the unnormalised
column overlap equation. -/
theorem reject (m : Fin 5 → ℂ) (hm : ∀ j, ‖m j‖ = 1) (h : Fin 5 → ℝ)
    (t : ℝ) (hh : ∀ j, |h j| ≤ t)
    (out : let s := 1 + ∑ j, m j
           2*t*(∑ j, |(star s*m j).im|) + t^2*(25+5*‖s‖) < |Complex.normSq s - 6|) :
    Complex.normSq (1 + ∑ j, m j * rot (h j)) ≠ 6 := by
  intro eq
  have hed := score_deviation m hm h t hh
  dsimp only at hed out
  rw [eq, abs_sub_comm] at hed
  exact (not_lt_of_ge hed) out

run_cmd
  for ax in (← Lean.collectAxioms ``reject) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in the quadratic Tao rejection"
end QatlibOpenQuestions.MUB6.TaoQuadratic
