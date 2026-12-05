import QatlibOpenQuestions.Concepts.ResolventCompiler.BalancedGridCertificate
import QatlibOpenQuestions.Concepts.ResolventCompiler.GridBlockNorm
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. The two inverse balance factors add at most
36n to the norm once the zero block row, column and corner have their
dimension-free moment bounds. No inverse norm is presumed in this step. -/
set_option autoImplicit false
namespace Qatlib.GridBalanceNormCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem sandwich_bound (A P : Matrix H H ℂ) (a r t : ℝ) (ha : 0 ≤ a)
    (hPA : ‖P*A‖ ≤ r) (hAP : ‖A*P‖ ≤ r) (hPAP : ‖P*A*P‖ ≤ t) :
    ‖(1+a • P)*A*(1+a • P)‖ ≤ ‖A‖+2*a*r+a^2*t := by
  have he : (1+a • P)*A*(1+a • P)=A+a • (P*A)+a • (A*P)+(a*a) • (P*A*P) := by
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul,Matrix.mul_assoc]
    abel
  have ht : ‖(1+a • P)*A*(1+a • P)‖ ≤
      ‖A‖+‖a • (P*A)‖+‖a • (A*P)‖+‖(a*a) • (P*A*P)‖ := by
    rw [he]
    have h1 := norm_add_le A (a • (P*A))
    have h2 := norm_add_le (A+a • (P*A)) (a • (A*P))
    have h3 := norm_add_le (A+a • (P*A)+a • (A*P)) ((a*a) • (P*A*P))
    linarith
  rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg ha,
    Real.norm_of_nonneg (mul_nonneg ha ha)] at ht
  have h1 := mul_le_mul_of_nonneg_left hPA ha
  have h2 := mul_le_mul_of_nonneg_left hAP ha
  have h3 := mul_le_mul_of_nonneg_left hPAP (mul_nonneg ha ha)
  nlinarith

noncomputable def zeroProjector (n : ℕ) : Matrix (Fin n × I) (Fin n × I) ℂ :=
  Matrix.diagonal (fun x => if x.1.val=0 then 1 else 0)

omit [Fintype I] in
theorem inverseBalance_eq (n : ℕ) : BalancedGridCertificateCandidate.inverseBalance (I := I) n=
    1+(Real.sqrt (n : ℝ)-1) • zeroProjector (I := I) n := by
  ext x y
  by_cases hxy : x=y
  · subst y
    by_cases hx : x.1.val=0 <;>
      simp [BalancedGridCertificateCandidate.inverseBalance,zeroProjector,hx,Complex.ofReal_sub]
  · simp [BalancedGridCertificateCandidate.inverseBalance,zeroProjector,hxy]

theorem inverse_balance_bound (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n × I) (Fin n × I) ℂ)
    (hPA : ‖zeroProjector n*A‖ ≤ 12*Real.sqrt (n : ℝ))
    (hAP : ‖A*zeroProjector n‖ ≤ 12*Real.sqrt (n : ℝ))
    (hPAP : ‖zeroProjector n*A*zeroProjector n‖ ≤ 12) :
    ‖BalancedGridCertificateCandidate.inverseBalance n*A*BalancedGridCertificateCandidate.inverseBalance n‖ ≤
      ‖A‖+36*(n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)
  have hs' : 1 ≤ Real.sqrt (n : ℝ) := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
  rw [inverseBalance_eq]
  have h := sandwich_bound A (zeroProjector n) (Real.sqrt (n : ℝ)-1)
    (12*Real.sqrt (n : ℝ)) 12 (by linarith) hPA hAP hPAP
  nlinarith

#print axioms sandwich_bound
#print axioms inverse_balance_bound
end Qatlib.GridBalanceNormCandidate
