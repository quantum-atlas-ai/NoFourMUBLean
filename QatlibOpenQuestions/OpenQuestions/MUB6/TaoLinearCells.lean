module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoQuadraticCases
import Lean.Util.CollectAxioms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Uniform physical exclusion for integer-tested first-order Tao boxes
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid

open TaoQuadratic

def QuadraticCell.linearCheck (c : QuadraticCell) : Bool := decide (
  0 < c.level ∧ (∀ i, c.digits i < c.level ∧ (2*c.digits i+1)*576 = 2*c.level*(c.indices i).val) ∧
  (314159265358979323847 / 10^20 : ℚ) ≤ c.level*c.timeUp ∧ 0 ≤ c.timeUp ∧
  let allowance := 5*c.timeUp + 5*(2/10^8)
  ((244948975/10^8 + allowance)^2 < normSqQ c.indices ∨
    0 < 244948974/10^8 - allowance ∧ normSqQ c.indices < (244948974/10^8 - allowance)^2))

private theorem rounded_score (k : Fin 5 → Fin 576) :
    Complex.normSq (overlap (fun i => embed (lo (k i)))) = (normSqQ k : ℝ) := by
  have hr : (overlap (fun i => embed (lo (k i)))).re = (sumRe k : ℝ) := by
    simp [overlap, embed, sumRe, Complex.add_re, Complex.mul_re]
  have hi : (overlap (fun i => embed (lo (k i)))).im = (sumIm k : ℝ) := by
    simp [overlap, embed, sumIm, Complex.add_im, Complex.mul_im]
  rw [Complex.normSq_apply, hr, hi]
  push_cast [normSqQ]
  ring

theorem QuadraticCell.linear_sound (c : QuadraticCell) (ok : c.linearCheck = true)
    (h : Fin 5 → ℝ) (hh : ∀ i, |h i| ≤ Real.pi / c.level) :
    Complex.normSq (1 + ∑ i, exactPhase (c.indices i).val * rot (h i)) ≠ 6 := by
  simp only [QuadraticCell.linearCheck, decide_eq_true_eq] at ok
  obtain ⟨hlev, _, hp, ht, gap⟩ := ok
  have bound : Real.pi / c.level ≤ (c.timeUp : ℝ) := by
    have positive : (0:ℝ) < c.level := by exact_mod_cast hlev
    have cast := (Rat.cast_le (K := ℝ)).mpr hp
    push_cast at cast
    apply (div_le_iff₀ positive).mpr
    linarith [Real.pi_lt_d20]
  let z := overlap (fun i => embed (lo (c.indices i)))
  have score : ‖z‖^2 = (normSqQ c.indices : ℝ) := (Complex.sq_norm _).trans (rounded_score _)
  have hlow : 244948974 / 10^8 ≤ Real.sqrt 6 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hhigh : Real.sqrt 6 ≤ 244948975 / 10^8 := Real.sqrt_le_iff.mpr (by norm_num)
  have hn : 0 ≤ (c.timeUp : ℝ) := by exact_mod_cast ht
  apply rounded_linear (fun i => exactPhase (c.indices i).val) (fun i => embed (lo (c.indices i)))
    (fun i => Complex.norm_exp_I_mul_ofReal _) (2/10^8) (fun i => integer_phase_error (c.indices i))
    h (c.timeUp : ℝ) (fun i => (hh i).trans bound)
  change _ < |‖z‖ - Real.sqrt 6|
  rcases gap with greater | ⟨pos, less⟩
  · have g := (Rat.cast_lt (K := ℝ)).mpr greater
    push_cast at g
    rw [← score] at g
    have very : (244948975 / 10^8 + (5 * (c.timeUp : ℝ) + 5 * (2 / 10^8))) < ‖z‖ :=
      (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp g
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have g := (Rat.cast_lt (K := ℝ)).mpr less
    have po := (Rat.cast_pos (K := ℝ)).mpr pos
    push_cast at g po
    rw [← score] at g
    have small := (sq_lt_sq₀ (norm_nonneg z) po.le).mp g
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- Both tests use the same midpoint table and the same angular input. -/
theorem QuadraticCell.physical_either (c : QuadraticCell) (ok : c.linearCheck = true ∨ c.check = true)
    (θ : Fin 5 → ℝ) (hθ : ∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :
    Complex.normSq (1 + ∑ i, rot (θ i)) ≠ 6 := by
  rcases ok with linear | quad
  · have facts := linear
    simp only [QuadraticCell.linearCheck, decide_eq_true_eq] at facts
    let φ := fun i => (2*(c.digits i : ℝ)+1)*Real.pi/c.level
    have mid (i : Fin 5) : φ i = 2 * Real.pi * (c.indices i).val / 576 := by
      have relation : (2*(c.digits i : ℝ)+1)*576 = 2*(c.level : ℝ)*(c.indices i).val := by
        exact_mod_cast (facts.2.1 i).2
      have hl : (c.level : ℝ) ≠ 0 := by exact_mod_cast facts.1.ne'
      have base : (2*(c.digits i : ℝ)+1) / c.level = 2*(c.indices i).val / (576 : ℝ) := by
        apply (div_eq_div_iff hl (by norm_num)).mpr
        linarith only [relation]
      dsimp only [φ]
      calc
        _ = Real.pi*((2*(c.digits i : ℝ)+1)/c.level) := by ring
        _ = _ := by rw [base]; ring
    have term (i : Fin 5) : exactPhase (c.indices i).val * rot (θ i - φ i) = rot (θ i) := by
      unfold exactPhase rot
      rw [← Complex.exp_add, ← mid]
      push_cast
      congr 1
      ring
    simpa only [term] using c.linear_sound linear (fun i => θ i - φ i) hθ
  · exact c.physical quad θ hθ

run_cmd
  for ax in (← Lean.collectAxioms ``QuadraticCell.physical_either) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the physical Tao tests: {ax}"

end QatlibOpenQuestions.MUB6.TaoPhaseGrid
