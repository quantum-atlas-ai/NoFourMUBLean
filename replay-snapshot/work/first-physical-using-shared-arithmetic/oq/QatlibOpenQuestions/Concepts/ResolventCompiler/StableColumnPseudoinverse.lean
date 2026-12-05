import QatlibOpenQuestions.Concepts.ResolventCompiler.FullColumnPseudoinverse
import QatlibOpenQuestions.Concepts.ResolventCompiler.StableInverseCertificate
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

/-! OQ source-PR candidate. A small perturbation of a rectangular
matrix with a certified bounded left inverse still has full column
rank. The constructed auxiliary inverse remains proof evidence. -/
set_option autoImplicit false
namespace Qatlib.StableColumnPseudoinverseCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
open scoped Matrix.Norms.L2Operator

theorem stable_left_inverse (C D : Matrix O I ℂ) (L : Matrix I O ℂ)
    (hLC : L*C=1) (r η : ℝ) (hr : 0 < r) (hL : ‖L‖ ≤ r)
    (he : ‖D-C‖ ≤ η) (hsmall : r*η ≤ 1/2) :
    ∃ K : Matrix I O ℂ, K*D=1 ∧ ‖K‖ ≤ 2*r := by
  have hη : 0 ≤ η := (norm_nonneg _).trans he
  have hd : ‖L*D-1‖ ≤ r*η := by
    rw [← hLC,← Matrix.mul_sub]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hL he (norm_nonneg _) hr.le)
  have hI : ‖(1 : Matrix I I ℂ)‖ ≤ (1 : ℝ) :=
    l2_norm_unitary_le_one (Submonoid.one_mem _)
  obtain ⟨V,_,hV,hVn,_⟩ := StableInverseCertificateCandidate.stable_inverse
    (1 : Matrix I I ℂ) 1 (L*D) (by simp) (by simp) 1 (r*η) hI hd (by simpa using! hsmall)
  refine ⟨V*L,?_,?_⟩
  · rw [Matrix.mul_assoc,hV]
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (by simpa only [mul_one] using! mul_le_mul hVn hL (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2*1))

theorem pseudoinverse_bounds (C D : Matrix O I ℂ) (L : Matrix I O ℂ)
    (hLC : L*C=1) (r η : ℝ) (hr : 0 < r) (hL : ‖L‖ ≤ r)
    (he : ‖D-C‖ ≤ η) (hsmall : r*η ≤ 1/2) :
    matrixPseudoinverse D*D=1 ∧ ‖matrixPseudoinverse D‖ ≤ 2*r ∧
      ∀ i : Fin (Fintype.card I), 0 < matrixSingularValues D i ∧
        (2*r)⁻¹ ≤ matrixSingularValues D i := by
  obtain ⟨K,hK,hKn⟩ := stable_left_inverse C D L hLC r η hr hL he hsmall
  exact ⟨FullColumnPseudoinverseCandidate.pseudoinverse_left D K hK,
    (FullColumnPseudoinverseCandidate.pseudoinverse_norm D K hK).trans hKn,
    FullColumnPseudoinverseCandidate.singular_gap D K hK (2*r) (by positivity) hKn⟩

#print axioms stable_left_inverse
#print axioms pseudoinverse_bounds
end Qatlib.StableColumnPseudoinverseCandidate
