import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedSlabs
import Mathlib.Analysis.Real.Pi.Bounds
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace QatlibDev.OpenQuestions.MUB6.SignedSeed

noncomputable def budget (Rs A : ℝ) : ℝ :=
  let q := Rs^2 * (1 + (A^2+6)/4)
  Real.sqrt ((Rs*(Real.sqrt 6+A)/2)^2 +
    (6*Real.pi/256 + q/(Real.sqrt 6+Real.sqrt (6-q)))^2)

/-- A positive nine-dimensional seed radius with a strict rational margin. -/
theorem budget_small (Rs A : ℝ) (hr : 0 ≤ Rs) (hr1 : Rs ≤ 1/32)
    (ha : 0 ≤ A) (ha2 : A ≤ 2) :
    Rs^2 * (1+(A^2+6)/4) < 6 ∧ budget Rs A < 1/8 := by
  let q := Rs^2*(1+(A^2+6)/4)
  have hrSq : Rs^2 ≤ (1/1024 : ℝ) := by nlinarith
  have hfactor : 1+(A^2+6)/4 ≤ (7/2 : ℝ) := by nlinarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ (7/2048 : ℝ) := calc
    q ≤ Rs^2*(7/2) := mul_le_mul_of_nonneg_left hfactor (sq_nonneg Rs)
    _ ≤ (1/1024)*(7/2) := mul_le_mul_of_nonneg_right hrSq (by norm_num)
    _ = _ := by norm_num
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hs0 := Real.sqrt_nonneg (6 : ℝ)
  have hs2 : (2 : ℝ) ≤ Real.sqrt 6 := by nlinarith
  have hs3 : Real.sqrt 6 ≤ (3 : ℝ) := by nlinarith
  have hd : (2 : ℝ) ≤ Real.sqrt 6+Real.sqrt (6-q) :=
    hs2.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hdp : 0 < Real.sqrt 6+Real.sqrt (6-q) := by linarith
  have hp0 : 0 ≤ q/(Real.sqrt 6+Real.sqrt (6-q)) := div_nonneg hq0 hdp.le
  have hp : q/(Real.sqrt 6+Real.sqrt (6-q)) ≤ (1/512 : ℝ) := by
    apply (div_le_iff₀ hdp).mpr
    nlinarith
  have ht0 : 0 ≤ Rs*(Real.sqrt 6+A)/2 := by positivity
  have ht : Rs*(Real.sqrt 6+A)/2 ≤ (5/64 : ℝ) := by
    have hprod := mul_le_mul hr1 (show Real.sqrt 6+A ≤ 5 by linarith)
      (by positivity : 0 ≤ Real.sqrt 6+A) (by norm_num : (0 : ℝ) ≤ 1/32)
    linarith
  have hu0 : 0 ≤ 6*Real.pi/256+q/(Real.sqrt 6+Real.sqrt (6-q)) :=
    add_nonneg (by positivity) hp0
  have hu : 6*Real.pi/256+q/(Real.sqrt 6+Real.sqrt (6-q)) ≤ (49/512 : ℝ) := by
    linarith [Real.pi_lt_four]
  refine ⟨by change q<6; linarith, ?_⟩
  change Real.sqrt ((Rs*(Real.sqrt 6+A)/2)^2+
    (6*Real.pi/256+q/(Real.sqrt 6+Real.sqrt (6-q)))^2) < 1/8
  apply (Real.sqrt_lt (by positivity) (by norm_num : (0 : ℝ) ≤ 1/8)).mpr
  nlinarith

noncomputable def mixAngle (j : Fin 64) : ℝ :=
  2*Real.pi*((j.val : ℝ)+1/2)/256
def rejectMixing (j : Fin 64) : Bool := decide (j.val ≤ 23 ∨ 40 ≤ j.val)

lemma mixing_left (j : Fin 64) (hj : j.val ≤ 23) : |mixAngle j| ≤ 7/12 := by
  have hjR : (j.val : ℝ) ≤ 23 := by exact_mod_cast hj
  have hp := Real.pi_pos
  have hm := mul_nonneg hp.le (sub_nonneg.mpr hjR)
  dsimp [mixAngle]
  rw [abs_of_nonneg (by positivity)]
  nlinarith [Real.pi_lt_d2]

lemma mixing_right (j : Fin 64) (hj : 40 ≤ j.val) :
    |Real.pi/2-mixAngle j| ≤ 7/12 := by
  have hjR : (40 : ℝ) ≤ j.val := by exact_mod_cast hj
  have hjS : (j.val : ℝ) ≤ 63 := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  have hp := Real.pi_pos
  have hl := mul_nonneg hp.le (sub_nonneg.mpr hjR)
  have hu := mul_nonneg hp.le (sub_nonneg.mpr hjS)
  dsimp [mixAngle]
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith [Real.pi_lt_d2]

/-- A finite, executable filter certifies entire comparison neighborhoods. -/
theorem rejected_cell_has_no_flat_completion (j : Fin 64) (hj : rejectMixing j = true)
    (a b c : ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hFlat : ∀ i k, Complex.normSq (A i k) = 1) :
    ¬ Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (A-comparison (unitaryRadianMatrix a (mixAngle j) b c)) ≤ 1/8 := by
  have h : j.val ≤ 23 ∨ 40 ≤ j.val := of_decide_eq_true hj
  rcases h with hl | hr
  · exact small_mixing_excluded A a _ b c (mixing_left j hl) hFlat
  · exact large_mixing_excluded A a _ b c (mixing_right j hr) hFlat

end QatlibDev.OpenQuestions.MUB6.SignedSeed
