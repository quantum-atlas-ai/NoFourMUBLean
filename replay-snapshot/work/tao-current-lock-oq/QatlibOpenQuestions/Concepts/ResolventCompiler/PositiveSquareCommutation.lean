module

public import Qatlib.Concepts.MpsAdaptation.MpsTransfer.HermitianSylvester

@[expose] public section

open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. A strictly positive Hermitian square factor
commutes with any Hermitian matrix that commutes with its square. The
imaginary commutator is Hermitian, so the pinned Sylvester coercivity
theorem applies without choosing or transporting a spectral basis. -/
set_option autoImplicit false
namespace Qatlib.PositiveSquareCommutationCandidate
open Matrix
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem commute_of_square (S P : Matrix I I ℂ) (hS : S.IsHermitian) (hP : P.IsHermitian)
    (μ : ℝ) (hμ : 0 < μ) (hfloor : (S-μ • (1 : Matrix I I ℂ)).PosSemidef)
    (hcomm : (S*S)*P=P*(S*S)) : S*P=P*S := by
  let Z := Complex.I • (S*P-P*S)
  have hskew : (S*P-P*S)ᴴ= -(S*P-P*S) := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hS.eq,hP.eq]
    abel
  have hZ : Z.IsHermitian := by
    change (Complex.I • (S*P-P*S))ᴴ=Complex.I • (S*P-P*S)
    rw [Matrix.conjTranspose_smul,hskew]
    simp only [Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg]
  have hzero : S*(S*P-P*S)+(S*P-P*S)*S=0 := by
    calc
      _ = (S*S)*P-P*(S*S) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hcomm
  have hsyl : S*Z+Z*S=0 := by
    dsimp only [Z]
    rw [Matrix.mul_smul,Matrix.smul_mul,← smul_add,hzero,smul_zero]
  have hbound := hermitian_sylvester_opNorm_coercive S S Z μ hμ hZ hfloor hfloor
  rw [hsyl,norm_zero] at hbound
  have hn : ‖Z‖=0 := by nlinarith [norm_nonneg Z]
  have hz : Complex.I • (S*P-P*S)=0 := norm_eq_zero.mp hn
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero)

#print axioms commute_of_square
end Qatlib.PositiveSquareCommutationCandidate
