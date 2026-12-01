module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoIntegerPhase
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLabelRadius
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# A first-order necessary condition for orthogonality between two actual Tao labels
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoLinearEdge

open TaoPhaseGrid Qatlib.MUB.TaoGraph

/-- The published radius consists of the projected spread and the last bin's radius. -/
theorem source_radius (l : Fin 155) : actualLabelRadius l ≤ 41/1000 := by
  have all : ∀ a : Fin 155, maximumNumerators[a.val]?.getD 0 ≤ 48 := by decide +kernel
  have hm : ((maximumNumerators[l.val]?.getD 0 : ℕ) : ℝ) ≤ 48 := by exact_mod_cast all l
  have h₁ : Real.sqrt (((maximumNumerators[l.val]?.getD 0 : ℕ) : ℝ) / (6 * 96^2)) ≤ 295/10000 := by
    calc
      _ ≤ Real.sqrt (48 / (6 * 96^2) : ℝ) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hm (by norm_num))
      _ ≤ _ := Real.sqrt_le_iff.mpr (by norm_num)
  have h₂ : Real.sqrt (29/6 : ℝ) ≤ 2208/1000 := by apply Real.sqrt_le_iff.mpr; norm_num
  unfold actualLabelRadius labelRadius
  linarith

def sumRe (k : Fin 6 → Fin 576) : ℤ := ∑ i, (integerTable (k i).val).1
def sumIm (k : Fin 6 → Fin 576) : ℤ := ∑ i, (integerTable (k i).val).2

private theorem l1_le (v : Fin 6 → ℝ) :
    ∑ i, |v i| ≤ Real.sqrt 6 * Real.sqrt (∑ i, v i^2) := by
  simpa [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin 6 => (1:ℝ))
    (fun i => |v i|)

private noncomputable def cycle (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

/-- Orthogonality is invariant under independent global phases. Here the
midpoint phases are actual order-576 phases and the offsets are in cycles. -/
theorem necessary (a b : Fin 155) (k : Fin 6 → Fin 576) (x y : Fin 6 → ℝ)
    (hx : Real.sqrt (∑ i, x i ^ 2) ≤ actualLabelRadius a)
    (hy : Real.sqrt (∑ i, y i ^ 2) ≤ actualLabelRadius b)
    (orth : ∑ i, exactPhase (k i).val *
      Complex.exp (Complex.I * ((2 * Real.pi * (y i - x i) : ℝ) : ℂ)) = 0) :
    100 * (sumRe k ^ 2 + sumIm k ^ 2) ≤ 169 * (10^8 : ℤ)^2 := by
  let p := fun i => embed (lo (k i))
  let m := fun i => exactPhase (k i).val
  change ∑ i, m i * cycle (y i - x i) = 0 at orth
  have single (i : Fin 6) :
      ‖p i - m i * cycle (y i - x i)‖ ≤ 2 / 10^8 + 2 * Real.pi * (|y i| + |x i|) := by
    have hm : ‖m i‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    have hd : ‖m i - m i * cycle (y i - x i)‖ ≤ 2 * Real.pi * (|y i|+|x i|) := by
      rw [show m i - m i * cycle (y i - x i) = -(m i * (cycle (y i-x i)-1)) by ring,
        norm_neg, norm_mul, hm, one_mul]
      unfold cycle
      have e := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(y i-x i))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)] at e
      exact e.trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))
    exact (norm_sub_le_norm_sub_add_norm_sub (p i) (m i) _).trans
      (add_le_add (by simpa only [p, m, norm_sub_rev] using integer_phase_error (k i)) hd)
  have h₁ := (l1_le x).trans (mul_le_mul_of_nonneg_left (hx.trans (source_radius a)) (by positivity))
  have h₂ := (l1_le y).trans (mul_le_mul_of_nonneg_left (hy.trans (source_radius b)) (by positivity))
  have he : ‖∑ i, p i‖ ≤ 6 * (2 / 10^8) + 2 * Real.pi * ((∑ i, |y i|) + ∑ i, |x i|) := by
    calc
      ‖∑ i, p i‖ = ‖∑ i, (p i - m i * cycle (y i - x i))‖ := by rw [Finset.sum_sub_distrib, orth, sub_zero]
      _ ≤ ∑ i, ‖p i - m i * cycle (y i - x i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, (2 / 10^8 + 2 * Real.pi * (|y i| + |x i|)) := Finset.sum_le_sum fun i _ => single i
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; simp
  have root : Real.sqrt 6 ≤ 49/20 := Real.sqrt_le_iff.mpr (by norm_num)
  have h3 : (∑ i, |y i|) + (∑ i, |x i|) ≤ 2*(49/20)*(41/1000) := by linarith
  have product := mul_le_mul (by linarith [Real.pi_lt_d2] : 2*Real.pi ≤ 2*(315/100))
    h3 (by positivity) (by norm_num)
  have hnorm : ‖∑ i, p i‖ ≤ 13/10 := by linarith
  have realEntry (i : Fin 6) : (p i).re = ((integerTable (k i).val).1 : ℝ)/10^8 := by
    calc
      _ = ((lo (k i)).1 : ℝ) := by simp [p, embed, Complex.add_re, Complex.mul_re]
      _ = _ := by simp [lo, unpack]
  have imagEntry (i : Fin 6) : (p i).im = ((integerTable (k i).val).2 : ℝ)/10^8 := by
    calc
      _ = ((lo (k i)).2 : ℝ) := by simp [p, embed, Complex.add_im, Complex.mul_im]
      _ = _ := by simp [lo, unpack]
  have hr : (∑ i, p i).re = (sumRe k : ℝ)/10^8 := by
    simp only [Complex.re_sum, realEntry, sumRe, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  have hi : (∑ i, p i).im = (sumIm k : ℝ)/10^8 := by
    simp only [Complex.im_sum, imagEntry, sumIm, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  have hs := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hnorm
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr, hi] at hs
  have scaled : (100 : ℝ) * ((sumRe k : ℝ)^2 + (sumIm k : ℝ)^2) ≤ 169*(10^8 : ℝ)^2 := by
    nlinarith only [hs]
  exact_mod_cast scaled

run_cmd
  for ax in (← Lean.collectAxioms ``necessary) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the Tao first-order edge bound: {ax}"

end QatlibOpenQuestions.MUB6.TaoLinearEdge
