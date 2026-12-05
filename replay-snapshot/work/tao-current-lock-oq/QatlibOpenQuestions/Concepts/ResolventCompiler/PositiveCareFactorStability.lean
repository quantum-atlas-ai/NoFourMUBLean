module

public import Mathlib.Tactic
public import Qatlib.Concepts.MpsAdaptation.MpsTransfer.HermitianSylvester
public import QatlibOpenQuestions.Concepts.ResolventCompiler.PositiveCareFactorsGeneric

@[expose] public section

open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ source-PR candidate. The actual positive-factor certificates
transport a Gram perturbation through all CARE factors. The only
square-root estimate is the pinned finite Hermitian Sylvester theorem;
the two inputs and their factors need not commute. -/
set_option autoImplicit false
namespace Qatlib.PositiveCareFactorStabilityCandidate
open Matrix PositiveCareFactorsCandidate
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem differences (D E : Data I) (c t ξ : ℝ) (hc : 0 < c) (ht : 0 < t)
    (ht1 : t ≤ 1/8) (hξ : 0 ≤ ξ)
    (hD : Certificate c (15*t/16) (17*t/16) D)
    (hE : Certificate c (15*t/16) (17*t/16) E)
    (hgram : ‖D.root*D.root-E.root*E.root‖ ≤ 2*(17*t/16)*ξ) :
    ‖D.root-E.root‖ ≤ 5*ξ/4 ∧ ‖D.radius-E.radius‖ ≤ ξ/4 ∧
      ‖D.tail-E.tail‖ ≤ 3*ξ/2 ∧ ‖D.factor-E.factor‖ ≤ 2*ξ/c ∧
      ‖D.inverse-E.inverse‖ ≤ 2*ξ/c^3 := by
  have hroot : ‖D.root-E.root‖ ≤ 5*ξ/4 := by
    calc
      _ ≤ ‖D.root*D.root-E.root*E.root‖/(2*(15*t/16)) :=
        hermitian_square_difference_bound D.root E.root (15*t/16) (by positivity)
          hD.root_hermitian hE.root_hermitian hD.root_floor hE.root_floor
      _ ≤ (2*(17*t/16)*ξ)/(2*(15*t/16)) :=
        div_le_div_of_nonneg_right hgram (by positivity)
      _ = (17/15 : ℝ)*ξ := by field_simp
      _ ≤ _ := by nlinarith
  have htξ : t*ξ ≤ (1/8 : ℝ)*ξ := mul_le_mul_of_nonneg_right ht1 hξ
  have hradius : ‖D.radius-E.radius‖ ≤ ξ/4 := by
    have h := hermitian_square_difference_bound D.radius E.radius 1 (by norm_num)
      hD.radius_hermitian hE.radius_hermitian
      (by simpa only [one_smul] using! hD.radius_floor)
      (by simpa only [one_smul] using! hE.radius_floor)
    rw [hD.radius_square,hE.radius_square] at h
    have he : (1+D.root*D.root)-(1+E.root*E.root)=D.root*D.root-E.root*E.root := by abel
    rw [he] at h
    calc
      _ ≤ ‖D.root*D.root-E.root*E.root‖/2 := by simpa only [mul_one] using! h
      _ ≤ (2*(17*t/16)*ξ)/2 := div_le_div_of_nonneg_right hgram (by norm_num)
      _ ≤ _ := by nlinarith [htξ]
  have htail : ‖D.tail-E.tail‖ ≤ 3*ξ/2 := by
    have he : D.tail-E.tail=(D.radius-E.radius)-(D.root-E.root) := by
      rw [hD.tail_eq,hE.tail_eq]
      abel
    rw [he]
    exact ((norm_sub_le _ _).trans (add_le_add hradius hroot)).trans_eq (by ring)
  have hfactor_square : ‖D.factor*D.factor-E.factor*E.factor‖ ≤ 3*ξ := by
    have he : D.root*D.tail-E.root*E.tail=
        D.root*(D.tail-E.tail)+(D.root-E.root)*E.tail := by noncomm_ring
    have hp : ‖D.root*D.tail-E.root*E.tail‖ ≤ (17*t/16)*(3*ξ/2)+5*ξ/4 := by
      rw [he]
      exact ((norm_add_le _ _).trans
        (add_le_add (norm_mul_le_of_le hD.root_norm htail)
          (norm_mul_le_of_le hroot hE.tail_norm))).trans_eq (by ring)
    rw [hD.factor_square,hE.factor_square,← smul_sub,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [hp,htξ]
  have hfactor : ‖D.factor-E.factor‖ ≤ 2*ξ/c := by
    calc
      _ ≤ ‖D.factor*D.factor-E.factor*E.factor‖/(2*c) :=
        hermitian_square_difference_bound D.factor E.factor c hc hD.factor_hermitian hE.factor_hermitian
          hD.factor_floor hE.factor_floor
      _ ≤ (3*ξ)/(2*c) := div_le_div_of_nonneg_right hfactor_square (by positivity)
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2*c) hc).2
        nlinarith
  have hinverse : ‖D.inverse-E.inverse‖ ≤ 2*ξ/c^3 := by
    have he : D.inverse-E.inverse=D.inverse*(E.factor-D.factor)*E.inverse := by
      symm
      calc
        _ = D.inverse*(E.factor*E.inverse)-(D.inverse*D.factor)*E.inverse := by noncomm_ring
        _ = _ := by rw [hE.inverse_right,hD.inverse_left,Matrix.mul_one,Matrix.one_mul]
    rw [he]
    have hf : ‖E.factor-D.factor‖ ≤ 2*ξ/c := by simpa only [norm_sub_rev] using! hfactor
    exact (norm_mul_le_of_le (norm_mul_le_of_le hD.inverse_norm hf) hE.inverse_norm).trans_eq
      (by field_simp)
  exact ⟨hroot,hradius,htail,hfactor,hinverse⟩

#print axioms differences
end Qatlib.PositiveCareFactorStabilityCandidate
