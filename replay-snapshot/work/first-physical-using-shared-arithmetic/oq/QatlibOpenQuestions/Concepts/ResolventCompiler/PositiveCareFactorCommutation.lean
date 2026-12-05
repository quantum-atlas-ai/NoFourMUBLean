module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.PositiveCareFactorsGeneric
public import QatlibOpenQuestions.Concepts.ResolventCompiler.PositiveSquareCommutation

@[expose] public section

open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. A Hermitian matrix commuting with a certified
Gram square commutes with every positive factor used by the CARE block
formulas. These are identities of the existing proof objects; no new
square-root or inverse oracle is introduced. -/
set_option autoImplicit false
namespace Qatlib.PositiveCareFactorCommutationCandidate
open Matrix PositiveCareFactorsCandidate
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem factors (D : Data I) (c l h : ℝ) (hc : 0 < c) (hl : 0 < l)
    (hD : Certificate c l h D) (P : Matrix I I ℂ) (hP : P.IsHermitian)
    (hgram : (D.root*D.root)*P=P*(D.root*D.root)) :
    Commute D.root P ∧ Commute D.radius P ∧ Commute D.tail P ∧
      Commute D.factor P ∧ Commute D.inverse P := by
  have hr : Commute D.root P := PositiveSquareCommutationCandidate.commute_of_square
    D.root P hD.root_hermitian hP l hl hD.root_floor hgram
  have hrad : Commute D.radius P := by
    apply PositiveSquareCommutationCandidate.commute_of_square D.radius P hD.radius_hermitian hP 1 (by norm_num)
      (by simpa only [one_smul] using! hD.radius_floor)
    rw [hD.radius_square]
    exact (Commute.one_left P).add_left (hr.mul_left hr)
  have ht : Commute D.tail P := by rw [hD.tail_eq]; exact hrad.sub_left hr
  have hf : Commute D.factor P := by
    apply PositiveSquareCommutationCandidate.commute_of_square D.factor P hD.factor_hermitian hP c hc hD.factor_floor
    rw [hD.factor_square,Matrix.smul_mul,Matrix.mul_smul,(hr.mul_left ht).eq]
  have hi : Commute D.inverse P := by
    change D.inverse*P=P*D.inverse
    calc
      _ = D.inverse*P*(D.factor*D.inverse) := by rw [hD.inverse_right,Matrix.mul_one]
      _ = D.inverse*(P*D.factor)*D.inverse := by noncomm_ring
      _ = D.inverse*(D.factor*P)*D.inverse := by rw [← hf.eq]
      _ = (D.inverse*D.factor)*P*D.inverse := by noncomm_ring
      _ = _ := by rw [hD.inverse_left,Matrix.one_mul]
  exact ⟨hr,hrad,ht,hf,hi⟩

#print axioms factors
end Qatlib.PositiveCareFactorCommutationCandidate
