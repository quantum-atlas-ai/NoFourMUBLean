import QatlibOpenQuestions.Concepts.ResolventCompiler.StableInverseCertificate
import QatlibOpenQuestions.Concepts.ResolventCompiler.GridPhasePrecision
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
/-! OQ source-PR candidate. Transfer an explicit ideal grid inverse
certificate to the actual finite preconditioner and its scale-4 corner.
The ideal inverse identities and 42n norm bound still require spectral
evidence; they are not inferred from an upper bound on C or its total inverse. -/
set_option autoImplicit false
namespace Qatlib.GridInverseCertificateCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem grid_inverse (C B D : Matrix I I ℂ) (hCB : C*B=1) (hBC : B*C=1)
    (n ε η : ℝ) (hn : 0 < n) (hε : ε ≤ 1) (hη : 0 ≤ η)
    (hB : ‖B‖ ≤ 42*n) (he : ‖D-C‖ ≤ η) (hbudget : η ≤ ε/((2 : ℝ)^14*n)) :
    ∃ B' : Matrix I I ℂ, D*B'=1 ∧ B'*D=1 ∧ ‖B'‖ ≤ 84*n ∧
      ‖B'-B‖ ≤ 3528*n^2*η ∧ ‖B'-B‖/n ≤ ε/4 ∧
      ((1/4 : ℝ) • D)*((4 : ℝ) • B')=1 ∧
      ((4 : ℝ) • B')*((1/4 : ℝ) • D)=1 ∧ ‖(4 : ℝ) • B'‖ ≤ 336*n := by
  have hbudget' : (2 : ℝ)^14*n*η ≤ ε := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^14*n)).mp hbudget
    nlinarith
  have hsmall : (42*n)*η ≤ 1/2 := by norm_num at hbudget'; nlinarith
  obtain ⟨B',hr,hl,hni,hdi⟩ := StableInverseCertificateCandidate.stable_inverse C B D hCB hBC
    (42*n) η hB he hsmall
  have hn' : ‖B'‖ ≤ 84*n := hni.trans_eq (by ring)
  have hd' : ‖B'-B‖ ≤ 3528*n^2*η := hdi.trans_eq (by ring)
  refine ⟨B',hr,hl,hn',hd',?_,?_,?_,?_⟩
  · apply (div_le_iff₀ hn).2
    have h := mul_le_mul_of_nonneg_left hbudget' hn.le
    norm_num at h
    nlinarith [mul_nonneg (sq_nonneg n) hη]
  · rw [Matrix.smul_mul,Matrix.mul_smul,hr,smul_smul]
    norm_num
  · rw [Matrix.smul_mul,Matrix.mul_smul,hl,smul_smul]
    norm_num
  · rw [norm_smul]
    norm_num
    nlinarith [hn']

theorem integer_grid_inverse (s p : ℕ) (C B D : Matrix I I ℂ)
    (hCB : C*B=1) (hBC : B*C=1) (hB : ‖B‖ ≤ 42*(2 : ℝ)^s)
    (he : ‖D-C‖ ≤ ((2 : ℝ)^p)⁻¹/((2 : ℝ)^14*(2 : ℝ)^s)) :
    ∃ B' : Matrix I I ℂ, D*B'=1 ∧ B'*D=1 ∧ ‖B'‖ ≤ 84*(2 : ℝ)^s ∧
      ‖B'-B‖/(2 : ℝ)^s ≤ ((2 : ℝ)^p)⁻¹/4 ∧
      ((1/4 : ℝ) • D)*((4 : ℝ) • B')=1 ∧
      ((4 : ℝ) • B')*((1/4 : ℝ) • D)=1 ∧ ‖(4 : ℝ) • B'‖ ≤ (336*2^s : ℕ) := by
  have hε : ((2 : ℝ)^p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨B',hr,hl,hn,_,hd,hr₄,hl₄,hn₄⟩ := grid_inverse C B D hCB hBC
    ((2 : ℝ)^s) (((2 : ℝ)^p)⁻¹) _ (by positivity) hε (by positivity) hB he le_rfl
  exact ⟨B',hr,hl,hn,hd,hr₄,hl₄,by exact_mod_cast hn₄⟩

#print axioms grid_inverse
#print axioms integer_grid_inverse
end Qatlib.GridInverseCertificateCandidate
