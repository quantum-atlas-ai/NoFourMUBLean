import QatlibOpenQuestions.Concepts.ResolventCompiler.FourierResolventCertificate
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
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. The ideal balanced grid has a genuine
two-sided inverse built from the finite resolvent list. Its zero-grid
corner is exactly n times the inverse certificate of I-M^n. Norm and
typed spectral/projector bounds are separate obligations. -/
set_option autoImplicit false
namespace Qatlib.BalancedGridCertificateCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral FourierResolventCertificateCandidate

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def balance (n : ℕ) : Matrix (Fin n × I) (Fin n × I) ℂ :=
  Matrix.diagonal (fun x => if x.1.val=0 then ((Real.sqrt (n : ℝ))⁻¹ : ℂ) else 1)

noncomputable def inverseBalance (n : ℕ) : Matrix (Fin n × I) (Fin n × I) ℂ :=
  Matrix.diagonal (fun x => if x.1.val=0 then (Real.sqrt (n : ℝ) : ℂ) else 1)

theorem balance_inverse_pair (n : ℕ) (hn : 0 < n) :
    balance (I := I) n*inverseBalance n=1 ∧ inverseBalance (I := I) n*balance n=1 := by
  have hs : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have h : balance (I := I) n*inverseBalance n=1 := by
    rw [balance,inverseBalance,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext x
    by_cases hx : x.1.val=0 <;> simp [hx,hs]
  exact ⟨h,_root_.mul_eq_one_comm.mp h⟩

omit [Fintype I] in
theorem inverseBalance_adjoint (n : ℕ) : (inverseBalance (I := I) n)ᴴ=inverseBalance n := by
  rw [inverseBalance,Matrix.diagonal_conjTranspose]
  apply congrArg Matrix.diagonal
  funext x
  by_cases hx : x.1.val=0 <;> simp [hx]

theorem inverseBalance_frame (n : ℕ) (hn : 0 < n) :
    inverseBalance (I := I) n*encodingFiber (⟨0,hn⟩ : Fin n)=
      (Real.sqrt (n : ℝ) : ℝ) • encodingFiber (I := I) (⟨0,hn⟩ : Fin n) := by
  ext ⟨j,i⟩ k
  by_cases hj : j=(⟨0,hn⟩ : Fin n)
  · subst j
    by_cases hik : i=k <;> simp [inverseBalance,Matrix.diagonal_mul,encodingFiber,Matrix.smul_apply,hik]
  · have hjv : j.val≠0 := by intro h; apply hj; exact Fin.ext h
    simp [inverseBalance,Matrix.diagonal_mul,encodingFiber,Matrix.smul_apply,hj,hjv]

noncomputable def matrix (n : ℕ) (M : Matrix I I ℂ) : Matrix (Fin n × I) (Fin n × I) ℂ :=
  balance n*unbalanced n M*balance n

noncomputable def inverse (n : ℕ) (M B : Matrix I I ℂ) : Matrix (Fin n × I) (Fin n × I) ℂ :=
  inverseBalance n*inverseUnbalanced n M B*inverseBalance n

theorem inverse_pair (n : ℕ) (hn : 0 < n) (M B : Matrix I I ℂ) (hB : (1-M^n)*B=1) :
    matrix n M*inverse n M B=1 ∧ inverse n M B*matrix n M=1 := by
  have ht := balance_inverse_pair (I := I) n hn
  have hu := unbalanced_inverse_pair n hn M B hB
  have h : matrix n M*inverse n M B=1 := by
    calc
      _ = balance n*(unbalanced n M*(balance (I := I) n*inverseBalance n)*inverseUnbalanced n M B)*inverseBalance n := by
        simp only [matrix,inverse,Matrix.mul_assoc]
      _ = _ := by rw [ht.1,Matrix.mul_one,hu.1,Matrix.mul_one,ht.1]
  exact ⟨h,_root_.mul_eq_one_comm.mp h⟩

theorem inverse_zero_corner (n : ℕ) (hn : 0 < n) (M B : Matrix I I ℂ) :
    compress (encodingFiber (⟨0,hn⟩ : Fin n)) (inverse n M B)
      (encodingFiber (⟨0,hn⟩ : Fin n))=(n : ℝ) • B := by
  let F : Matrix (Fin n × I) I ℂ := encodingFiber (⟨0,hn⟩ : Fin n)
  have hc : compress F (inverse n M B) F=
      compress (inverseBalance n*F) (inverseUnbalanced n M B) (inverseBalance n*F) := by
    simp only [compress,inverse,Matrix.conjTranspose_mul,inverseBalance_adjoint,Matrix.mul_assoc]
  change compress F _ F=_
  rw [hc,inverseBalance_frame n hn]
  have hs (a : ℝ) : compress (a • F) (inverseUnbalanced n M B) (a • F)=
      (a*a) • compress F (inverseUnbalanced n M B) F := by
    simp only [compress,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [hs,← pow_two,Real.sq_sqrt (by positivity),FourierResolventCertificateCandidate.inverse_zero_corner n hn]

#print axioms inverse_pair
#print axioms inverse_zero_corner
end Qatlib.BalancedGridCertificateCandidate
