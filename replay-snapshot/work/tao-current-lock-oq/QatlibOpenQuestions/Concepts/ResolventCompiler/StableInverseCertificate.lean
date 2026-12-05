import QatlibOpenQuestions.Concepts.ResolventCompiler.GridPreconditionerPerturbation
import Mathlib.Analysis.SpecificLimits.Normed
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. A genuine two-sided inverse of a perturbed
matrix follows from a paid ideal inverse certificate and small norm error.
The geometric-series inverse is proof evidence, not a supplied quantum
gate, classical data-production algorithm or uncharged matrix inversion. -/
set_option autoImplicit false
namespace Qatlib.StableInverseCertificateCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem stable_inverse (C B D : Matrix I I ℂ) (hCB : C*B=1) (hBC : B*C=1)
    (α δ : ℝ) (hB : ‖B‖ ≤ α) (he : ‖D-C‖ ≤ δ) (hsmall : α*δ ≤ 1/2) :
    ∃ B' : Matrix I I ℂ, D*B'=1 ∧ B'*D=1 ∧ ‖B'‖ ≤ 2*α ∧ ‖B'-B‖ ≤ 2*α^2*δ := by
  let t := 1-B*D
  have htEq : t= -(B*(D-C)) := by
    dsimp only [t]
    rw [Matrix.mul_sub,hBC]
    abel
  have ht : ‖t‖ ≤ 1/2 := by
    rw [htEq,norm_neg]
    exact (norm_mul_le_of_le hB he).trans hsmall
  have ht' : ‖t‖ < 1 := by linarith
  let V := Units.oneSub t ht'
  have hv : (V : Matrix I I ℂ)=B*D := by
    change 1-(1-B*D)=B*D
    abel
  have hVi : ‖(↑V⁻¹ : Matrix I I ℂ)‖ ≤ 2 := by
    change ‖∑' n : ℕ, t^n‖ ≤ 2
    have hg : ‖∑' n : ℕ, t^n‖ ≤ ‖(1 : Matrix I I ℂ)‖-1+(1-‖t‖)⁻¹ :=
      tsum_geometric_le_of_norm_lt_one t ht'
    have hi : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := l2_norm_unitary_le_one (Submonoid.one_mem _)
    have hd : (1-‖t‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  let B' : Matrix I I ℂ := (↑V⁻¹ : Matrix I I ℂ)*B
  have hleft : B'*D=1 := by
    dsimp only [B']
    rw [Matrix.mul_assoc,← hv]
    exact V.inv_val
  have hfact : C*(V : Matrix I I ℂ)=D := by
    rw [hv,← Matrix.mul_assoc,hCB,Matrix.one_mul]
  have hvv : (V : Matrix I I ℂ)*(↑V⁻¹ : Matrix I I ℂ)=1 := V.val_inv
  have hright : D*B'=1 := by
    dsimp only [B']
    calc
      _ = C*((V : Matrix I I ℂ)*(↑V⁻¹ : Matrix I I ℂ))*B := by
        rw [← hfact]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hvv,Matrix.mul_one,hCB]
  have hn : ‖B'‖ ≤ 2*α := norm_mul_le_of_le hVi hB
  have hdiff : B'-B=B'*(C-D)*B := by
    symm
    calc
      _ = B'*(C*B)-(B'*D)*B := by noncomm_ring
      _ = _ := by rw [hCB,hleft,Matrix.mul_one,Matrix.one_mul]
  refine ⟨B',hright,hleft,hn,?_⟩
  rw [hdiff]
  have he' : ‖C-D‖ ≤ δ := by simpa only [norm_sub_rev] using! he
  have hh := norm_mul_le_of_le (norm_mul_le_of_le hn he') hB
  exact hh.trans_eq (by ring)

#print axioms stable_inverse
end Qatlib.StableInverseCertificateCandidate
