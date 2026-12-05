import QatlibOpenQuestions.Concepts.ResolventCompiler.FinitePhysicalCongruence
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
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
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

/-! OQ local candidate. Preserve the actual decoded congruence identity
when estimating state direction. The balanced inverse bound controls
relative error before an extra physical condition-number loss is paid. -/
set_option autoImplicit false
namespace Qatlib.PhysicalWordRelativeErrorCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral FinitePhysicalCongruenceCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem decoded_identity (thi : ℚ) (hthi : 0 < thi) (hthi1 : thi ≤ 1/8) (parity : I → Bool)
    (Q : Matrix H H ℂ) (hQ : Q ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body)
    (L R : Matrix H I ℂ) (hL : IsIsometry L) (hR : IsIsometry R) (α : ℝ) (hα : 0 < α) :
    let c := (RationalBalanceDataCandidate.packet thi).rotation.1
    (α/(c : ℝ)) • compress (frame L) (evaluate (query Q) (program thi parity L R body)) (frame R)=
      BalanceCongruenceCandidate.congruence c parity (α • compress L (evaluate Q body) R) := by
  try dsimp only
  have he : BlockEncoding (α • compress L (evaluate Q body) R) (evaluate Q body) L R α 0 :=
    ⟨hb.evaluate_unitary hQ,hL,hR,hα,le_rfl,by simp⟩
  have hp := actual_congruence thi hthi hthi1 parity Q hQ body hb L R _ α 0 he
  try dsimp only at hp
  have hz := hp.2.1.error_le
  rw [zero_div] at hz
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hz)).symm

theorem relative_error (thi : ℚ) (hthi : 0 < thi) (hthi1 : thi ≤ 1/8) (parity : I → Bool)
    (Q : Matrix H H ℂ) (hQ : Q ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body)
    (L R : Matrix H I ℂ) (X Xinv : Matrix I I ℂ) (hXX : X*Xinv=1)
    (α ε r : ℝ) (hXi : ‖Xinv‖ ≤ r) (hX : BlockEncoding X (evaluate Q body) L R α ε) :
    let c := (RationalBalanceDataCandidate.packet thi).rotation.1
    ‖((α/(c : ℝ)) • compress (frame L) (evaluate (query Q) (program thi parity L R body)) (frame R))*
      BalanceCongruenceCandidate.inverseCongruence c parity Xinv-1‖ ≤ r*ε/(c : ℝ) := by
  try dsimp only
  have hp := RationalBalanceDataCandidate.packet_parameters thi hthi hthi1
  have hc1 : ((RationalBalanceDataCandidate.packet thi).rotation.1 : ℝ) ≤ 1 := by
    have h : (RationalBalanceDataCandidate.packet thi).rotation.1 ≤ 1 := hp.2.1.trans (by norm_num)
    exact_mod_cast h
  rw [decoded_identity thi hthi hthi1 parity Q hQ body hb L R hX.left_isometry hX.right_isometry α hX.normalization_pos]
  exact BalanceCongruenceCandidate.relative_error _ hp.1 hc1 parity _ X Xinv hXX r ε hXi
    (by simpa only [norm_sub_rev] using! hX.error_le)

#print axioms decoded_identity
#print axioms relative_error
end Qatlib.PhysicalWordRelativeErrorCandidate
