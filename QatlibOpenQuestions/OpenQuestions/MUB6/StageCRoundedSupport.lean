module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCEuclideanSupport
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoIntegerPhase
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Util.CollectAxioms

/-!
# Finite bounds for the centre norm and Euclidean support gradient of a label pair
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.StageCSupport

open TaoPhaseGrid

def rowRe (k : Fin 6 → Fin 576) : ℚ := ∑ i, (lo (k i)).1
def rowIm (k : Fin 6 → Fin 576) : ℚ := ∑ i, (lo (k i)).2
def roundedScore (k : Fin 6 → Fin 576) : ℚ := (rowRe k)^2 + (rowIm k)^2
def projectedEntry (k : Fin 6 → Fin 576) (i : Fin 6) : ℚ :=
  rowRe k * (lo (k i)).2 - rowIm k * (lo (k i)).1
def gradUpperSq (k : Fin 6 → Fin 576) : ℚ := ∑ i, (|projectedEntry k i| + 25/10^8)^2
noncomputable def gridPhase (k : Fin 6 → Fin 576) (i : Fin 6) := exactPhase (k i).val

private theorem midpoint_info (k : Fin 6 → Fin 576) :
    let s := ∑ i, gridPhase k i
    let d := ∑ i, embed (lo (k i))
    ‖s-d‖ ≤ 12/10^8 ∧ d.re = (rowRe k : ℝ) ∧ d.im = (rowIm k : ℝ) ∧
      ‖d‖^2 = (roundedScore k : ℝ) := by
  let m := gridPhase k
  let p := fun i => embed (lo (k i))
  let s := ∑ i, m i
  let d := ∑ i, p i
  have hp (i : Fin 6) : ‖m i-p i‖ ≤ 2/10^8 := integer_phase_error (k i)
  have err : ‖s-d‖ ≤ 12/10^8 := by
    dsimp only [s,d]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, ‖m i-p i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 6, (2/10^8 : ℝ) := Finset.sum_le_sum fun i _ => hp i
      _ = _ := by norm_num
  have pre (i : Fin 6) : (p i).re = ((lo (k i)).1 : ℝ) := by simp [p,embed,Complex.add_re,Complex.mul_re]
  have pim (i : Fin 6) : (p i).im = ((lo (k i)).2 : ℝ) := by simp [p,embed,Complex.add_im,Complex.mul_im]
  have dre : d.re = (rowRe k : ℝ) := by simp only [d, Complex.re_sum, pre, rowRe, Rat.cast_sum]
  have dim : d.im = (rowIm k : ℝ) := by simp only [d, Complex.im_sum, pim, rowIm, Rat.cast_sum]
  have dn : ‖d‖^2 = (roundedScore k : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply, dre, dim]
    push_cast [roundedScore]
    ring
  exact ⟨err, dre, dim, dn⟩

/-- An outward lower bound on the exact centre norm, on the same table as the upper bound. -/
theorem rounded_lower (k : Fin 6 → Fin 576) (l : ℚ) (hl : 0 ≤ l)
    (check : l = 0 ∨ (l+12/10^8)^2 ≤ roundedScore k) :
    (l : ℝ) ≤ ‖∑ i, gridPhase k i‖ := by
  rcases check with rfl | lower
  · simp
  obtain ⟨err, _, _, dn⟩ := midpoint_info k
  have low := (Rat.cast_le (K := ℝ)).mpr lower
  push_cast at low
  have hl' : (0 : ℝ) ≤ l := by exact_mod_cast hl
  rw [← dn] at low
  have reached := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ l+12/10^8) (norm_nonneg _)).mp low
  have diff := (abs_norm_sub_norm_le _ _).trans err
  linarith [(abs_le.mp diff).1]

/-- All six exact centre phases and the projected gradient are covered by two rational
inequalities. The rounding allowance also covers a possibly nonzero first coordinate. -/
theorem rounded_bounds (k : Fin 6 → Fin 576) (n g : ℚ)
    (hn : 12/10^8 ≤ n) (hn2 : roundedScore k ≤ (n-12/10^8)^2)
    (hg : 0 ≤ g) (hg2 : gradUpperSq k ≤ g^2) :
    ‖∑ j, gridPhase k j‖ ≤ (n : ℝ) ∧ grad (gridPhase k) ≤ (g : ℝ) := by
  let m := gridPhase k
  let p := fun i => embed (lo (k i))
  let s := ∑ i, m i
  let d := ∑ i, p i
  have hm (i : Fin 6) : ‖m i‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hp (i : Fin 6) : ‖m i - p i‖ ≤ 2/10^8 := integer_phase_error (k i)
  obtain ⟨err, dre, dim, dn⟩ := midpoint_info k
  change ‖s-d‖ ≤ _ at err
  change d.re = _ at dre
  change d.im = _ at dim
  change ‖d‖^2 = _ at dn
  have pre (i : Fin 6) : (p i).re = ((lo (k i)).1 : ℝ) := by simp [p,embed,Complex.add_re,Complex.mul_re]
  have pim (i : Fin 6) : (p i).im = ((lo (k i)).2 : ℝ) := by simp [p,embed,Complex.add_im,Complex.mul_im]
  have hn' := (Rat.cast_le (K := ℝ)).mpr hn
  have hn2' := (Rat.cast_le (K := ℝ)).mpr hn2
  push_cast at hn' hn2'
  have bd : ‖d‖ ≤ (n : ℝ)-12/10^8 :=
    (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp (by rw [dn]; exact hn2')
  have ds : ‖d‖ ≤ 6+12/10^8 := by
    have hs : ‖s‖ ≤ 6 := (norm_sum_le _ _).trans (by simp [hm])
    have e := (abs_norm_sub_norm_le s d).trans err
    linarith [(abs_le.mp e).1]
  constructor
  · have e := (abs_norm_sub_norm_le s d).trans err
    change ‖s‖ ≤ _
    linarith [(abs_le.mp e).2]
  · have bound (i : Fin 6) : |(star s * m i).im| ≤ |(projectedEntry k i : ℝ)| + 25/10^8 := by
      have value : (star d*p i).im = (projectedEntry k i : ℝ) := by
        rw [Complex.mul_im, show (star d).re = d.re by simp, show (star d).im = -d.im by simp,
          dre, dim, pre, pim]
        push_cast [projectedEntry]
        ring
      have e : ‖star s*m i - star d*p i‖ ≤ 25/10^8 := by
        rw [show star s*m i - star d*p i = star (s-d)*m i + star d*(m i-p i) by rw [star_sub]; ring]
        have e₁ : ‖star (s-d)*m i‖ ≤ 12/10^8 := by simpa only [norm_mul,norm_star,hm,mul_one] using err
        have e₂ : ‖star d*(m i-p i)‖ ≤ (6+12/10^8)*(2/10^8) := by
          rw [norm_mul,norm_star]
          exact mul_le_mul ds (hp i) (norm_nonneg _) (by norm_num)
        linarith [norm_add_le (star (s-d)*m i) (star d*(m i-p i))]
      have hi := (Complex.abs_im_le_norm (star s*m i - star d*p i)).trans e
      rw [Complex.sub_im, value] at hi
      have tri := abs_sub_le (star s*m i).im (projectedEntry k i : ℝ) 0
      simp only [sub_zero] at tri
      linarith
    have hsq : (∑ i, (star s*m i).im^2) ≤ (gradUpperSq k : ℝ) := by
      simp only [gradUpperSq, Rat.cast_sum, Rat.cast_pow, Rat.cast_add, Rat.cast_abs, Rat.cast_div,
        Rat.cast_ofNat]
      apply Finset.sum_le_sum
      intro i _
      have hi := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (bound i)
      simpa only [sq_abs] using hi
    have hreal := (Rat.cast_le (K := ℝ)).mpr hg2
    push_cast at hreal
    exact Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hg, hsq.trans hreal⟩

run_cmd
  for ax in (← Lean.collectAxioms ``rounded_bounds) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in rounded Stage C gradient bounds: {ax}"

end QatlibOpenQuestions.MUB6.StageCSupport
