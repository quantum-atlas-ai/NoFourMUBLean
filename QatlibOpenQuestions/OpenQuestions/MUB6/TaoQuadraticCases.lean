module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoIntegerPhase
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRoundedSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Actual noninitial Tao bins eliminated by the quadratic rule
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid

open QatlibOpenQuestions.MUB6.TaoQuadratic

structure QuadraticCell where
  level : ℕ
  digits : Fin 5 → ℕ
  indices : Fin 5 → Fin 576
  timeUp : ℚ
  normUp : ℚ

def sumRe (k : Fin 5 → Fin 576) : ℚ := 1 + ∑ i, (lo (k i)).1
def sumIm (k : Fin 5 → Fin 576) : ℚ := ∑ i, (lo (k i)).2
def normSqQ (k : Fin 5 → Fin 576) : ℚ := (sumRe k)^2 + (sumIm k)^2
def gradientQ (k : Fin 5 → Fin 576) : ℚ :=
  ∑ i, |sumRe k*(lo (k i)).2 - sumIm k*(lo (k i)).1|

def QuadraticCell.check (c : QuadraticCell) : Bool := decide (
  0 < c.level ∧ (∀ i, c.digits i < c.level ∧ (2*c.digits i+1)*576 = 2*c.level*(c.indices i).val) ∧
  (314159265358979323847 / 10^20 : ℚ) ≤ c.level*c.timeUp ∧
  0 ≤ c.normUp ∧ normSqQ c.indices ≤ c.normUp^2 ∧
  let ε : ℚ := 2/10^8
  5*ε*(12+5*ε) + 2*c.timeUp*(gradientQ c.indices + 60*ε) +
    c.timeUp^2*(25+5*(c.normUp+5*ε)) < |normSqQ c.indices - 6|)

private theorem coords (k : Fin 5 → Fin 576) :
    (overlap (fun i => embed (lo (k i)))).re = (sumRe k : ℝ) ∧
    (overlap (fun i => embed (lo (k i)))).im = (sumIm k : ℝ) := by
  simp [overlap, embed, sumRe, sumIm, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]

/-- Check a closed angular box, with the original halfwidth π/M. -/
theorem QuadraticCell.sound (c : QuadraticCell) (ok : c.check = true)
    (h : Fin 5 → ℝ) (hh : ∀ i, |h i| ≤ Real.pi / c.level) :
    Complex.normSq (1 + ∑ i, exactPhase (c.indices i).val * rot (h i)) ≠ 6 := by
  simp only [QuadraticCell.check, decide_eq_true_eq] at ok
  obtain ⟨hlev, _, hpi, hpos, hx, hout⟩ := ok
  let k := c.indices
  let p := fun i => embed (lo (k i))
  have hcoord := coords k
  have en : Complex.normSq (overlap p) = (normSqQ k : ℝ) := by
    rw [Complex.normSq_apply, hcoord.1, hcoord.2]
    push_cast [normSqQ]
    ring
  have gg : (∑ i, |(star (overlap p)*p i).im|) = (gradientQ k : ℝ) := by
    simp only [gradientQ, Rat.cast_sum, Rat.cast_abs, Rat.cast_sub, Rat.cast_mul]
    apply Finset.sum_congr rfl
    intro i _
    have pr : (p i).re = ((lo (k i)).1 : ℝ) := by
      simp [p, embed, Complex.add_re, Complex.mul_re]
    have pi' : (p i).im = ((lo (k i)).2 : ℝ) := by
      simp [p, embed, Complex.add_im, Complex.mul_im]
    have hr : (overlap p).re = (sumRe k : ℝ) := hcoord.1
    have hI : (overlap p).im = (sumIm k : ℝ) := hcoord.2
    rw [Complex.mul_im, show (star (overlap p)).re = (overlap p).re by simp,
      show (star (overlap p)).im = -(overlap p).im by simp, hr, hI, pr, pi']
    congr 1
    ring
  have hx' : (normSqQ k : ℝ) ≤ (c.normUp : ℝ)^2 := by exact_mod_cast hx
  have hpos' : (0:ℝ) ≤ c.normUp := by exact_mod_cast hpos
  have normUp : ‖overlap p‖ ≤ (c.normUp : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) hpos').mp
    rwa [Complex.sq_norm, en]
  have htime : Real.pi / c.level ≤ (c.timeUp : ℝ) := by
    have lev : (0:ℝ) < c.level := by exact_mod_cast hlev
    have h':= (Rat.cast_le (K := ℝ)).mpr hpi
    push_cast at h'
    apply (div_le_iff₀ lev).mpr
    linarith [Real.pi_lt_d20]
  apply rounded_reject (fun i => exactPhase (k i).val) p
    (fun i => Complex.norm_exp_I_mul_ofReal _) (2/10^8) (by norm_num) (by norm_num)
    (fun i => integer_phase_error (k i)) h (c.timeUp : ℝ) (fun i => (hh i).trans htime)
    (c.normUp : ℝ) ((gradientQ k : ℝ) + 60*(2/10^8)) normUp (by rw [gg])
  rw [en]
  have hout' := (Rat.cast_lt (K := ℝ)).mpr hout
  push_cast at hout'
  exact hout'

/-- First column of the actual Tao matrix. Express the exclusion on the input
angles themselves, in the published five-digit box. -/
theorem QuadraticCell.physical (c : QuadraticCell) (ok : c.check = true)
    (θ : Fin 5 → ℝ) (hθ : ∀ i,
      |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :
    Complex.normSq (1 + ∑ i, rot (θ i)) ≠ 6 := by
  have facts := ok
  simp only [QuadraticCell.check, decide_eq_true_eq] at facts
  let φ := fun i => (2*(c.digits i : ℝ)+1)*Real.pi/c.level
  have hcent (i : Fin 5) : φ i = 2 * Real.pi * (c.indices i).val / 576 := by
    have hn : (2*(c.digits i : ℝ)+1)*576 = 2*(c.level : ℝ)*(c.indices i).val := by
      exact_mod_cast (facts.2.1 i).2
    have hl : (c.level : ℝ) ≠ 0 := by exact_mod_cast facts.1.ne'
    have base : (2*(c.digits i : ℝ)+1) / c.level = 2*(c.indices i).val / (576 : ℝ) := by
      apply (div_eq_div_iff hl (by norm_num)).mpr
      linarith only [hn]
    dsimp only [φ]
    calc
      _ = Real.pi*((2*(c.digits i : ℝ)+1)/c.level) := by ring
      _ = _ := by rw [base]; ring
  have hv (i : Fin 5) : exactPhase (c.indices i).val * rot (θ i - φ i) = rot (θ i) := by
    unfold exactPhase rot
    rw [← Complex.exp_add, ← hcent]
    push_cast
    congr 1
    ring
  simpa only [hv] using c.sound ok (fun i => θ i - φ i) hθ

/-- Column 0, original digits [0, 0, 0, 2, 6], at level 12. -/
def level12 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 2, 6], ![24, 24, 24, 120, 312], 26179939/10^8, 351871305/10^8⟩
theorem level12_checks : level12.check = true := by decide +kernel

/-- Column 0, original digits [0, 1, 1, 9, 9], at level 24. -/
def level24 : QuadraticCell :=
  ⟨24, ![0, 1, 1, 9, 9], ![12, 36, 36, 228, 228], 13089970/10^8, 308873286/10^8⟩
theorem level24_checks : level24.check = true := by decide +kernel

/-- Column 0, original digits [7, 0, 1, 32, 32], at level 48. -/
def level48 : QuadraticCell :=
  ⟨48, ![7, 0, 1, 32, 32], ![90, 6, 18, 390, 390], 6544985/10^8, 274099892/10^8⟩
theorem level48_checks : level48.check = true := by decide +kernel

/-- Column 0, original digits [8, 0, 30, 30, 74], at level 96. -/
def level96 : QuadraticCell :=
  ⟨96, ![8, 0, 30, 30, 74], ![51, 3, 183, 183, 447], 3272493/10^8, 259378110/10^8⟩
theorem level96_checks : level96.check = true := by decide +kernel

/-- Actual later-level witnesses share the same physical rejection theorem. -/
theorem later_cells : ∀ c ∈ [level12, level24, level48, level96], ∀ θ : Fin 5 → ℝ,
    (∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) →
    Complex.normSq (1 + ∑ i, rot (θ i)) ≠ 6 := by
  intro c hc
  apply c.physical
  have hchecks : [level12,level24,level48,level96].all QuadraticCell.check = true := by
    simp [level12_checks, level24_checks, level48_checks, level96_checks]
  exact List.all_eq_true.mp hchecks _ hc

run_cmd
  for ax in (← Lean.collectAxioms ``later_cells) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in original Tao cell witnesses"
end QatlibOpenQuestions.MUB6.TaoPhaseGrid
