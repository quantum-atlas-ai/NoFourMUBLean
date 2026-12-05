import QatlibOpenQuestions.Concepts.ResolventCompiler.CalibratedSourceLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteInverseCorrection
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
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
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.NonNormalSpec.ResolventWord
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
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
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-!
Generic OQ source-PR candidate. The unknown input is the original supplied
controlled raw source. Public finite data, full dirty-work semantics and
literal adjoints are retained. This matrix-macro port does not supply the
upstream physical-bias evidence, elementary synthesis or original-unit proof.
-/
set_option autoImplicit false
namespace Qatlib.CalibratedSourceConsumerCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate CalibratedSourceLayoutCandidate
open GainCalibrationCandidate FiniteInverseCorrectionCandidate

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem rawLift_unitary (O : Matrix (K × I) (K × I) ℂ)
    (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) :
    NativeAmplifiedBodyCandidate.rawLift O ∈ Matrix.unitaryGroup ((Bool × K) × I) ℂ :=
  (relabelWiring (Equiv.prodAssoc Bool K I).symm).unitary _ (parallelOracle_unitary hO)

/-- The source accepted by the merged port is the actual reindexed cubic word,
with its original raw-source bias and every private flag retained. -/
theorem actual_source_consumer (γ : ℚ) (hγ : 1 ≤ γ) (p : ℕ)
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) (seed : K)
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (hHn : ‖H‖ ≤ 1/2)
    (hbias : ‖(γ : ℝ) • compress (encodingFiber seed) O (encodingFiber seed)-H‖ ≤
      (1/2 : ℝ)^p/32) :
    let pair := (calibrationData γ).1
    let cs := CalibratedSourceLayoutCandidate.body (I := I) γ pair seed
    let U := source γ pair seed O
    let B := actualBlock γ O (encodingFiber seed)
    WellFormedAdjointCircuit cs ∧
      ProjectedUnitaryEncoding B U (encodingFiber (false,(false,seed)))
        (encodingFiber (false,(false,seed))) ∧
      B.IsHermitian ∧ ‖B‖ ≤ 15/16 ∧
      ‖correctionMatrix γ (correctionOrder p) B-H‖ ≤ (1/2 : ℝ)^p/16 ∧
      adjointQueryCount cs=2*loopDegree γ ∧ adjointGateCount cs=7*loopDegree γ-2 := by
  try dsimp only
  let F := encodingFiber (I := I) seed
  let R := scaleEightFrame (tagFrame false F)
  let V := TensorGate (1 : Matrix Bool Bool ℂ) (controlOracle O)
  let B := actualBlock γ O F
  have hF : IsIsometry F := encodingFiber_isIsometry seed
  have heps : (1/2 : ℝ)^p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hbweak : ‖(γ : ℝ) • compress F O F-H‖ ≤ 1/32 := hbias.trans (by linarith)
  have hr := CalibratedCubicBodyCandidate.rawBody_consumer γ hγ O hO F hF H hH hHn hbweak
  try dsimp only at hr
  have hc : B=CalibratedCubicBodyCandidate.response γ
      (ActualSymmetrizationCandidate.hermitianPart (compress F O F)) := hr.2.1.encoded
  have hz := actual_corrected_generator γ hγ p O hO F hF H hH hHn hbias
  try dsimp only at hz
  have hu : source γ (calibrationData γ).1 seed O=
      relabelGate (wholeLayout K I) (evaluate V (CalibratedCubicBodyCandidate.rawBody γ F)) := by
    rw [source_evaluate,rawFromPair_default]
  have hcs : WellFormedAdjointCircuit
      (CalibratedSourceLayoutCandidate.body (I := I) γ (calibrationData γ).1 seed) := by
    apply (relabelWiring (layout K I)).word_wellFormed
    rw [rawFromPair_default]
    exact hr.1
  have henc : ProjectedUnitaryEncoding B (source γ (calibrationData γ).1 seed O)
      (encodingFiber (false,(false,seed))) (encodingFiber (false,(false,seed))) := by
    refine ⟨?_,encodingFiber_isIsometry _,encodingFiber_isIsometry _,?_⟩
    · rw [hu]
      exact (relabelWiring (wholeLayout K I)).unitary _ hr.2.1.unitary
    · rw [hu,← source_frame seed,coordinateFrame_compress]
      rfl
  have hcounts := (relabelWiring (layout K I)).word_counts
    (rawFromPair (I := I) γ (calibrationData γ).1 seed)
  rw [rawFromPair_default] at hcounts
  have hB : B.IsHermitian := by rw [hc]; exact hr.2.2.1
  have hBn : ‖B‖ ≤ 15/16 := by rw [hc]; exact hr.2.2.2.1
  refine ⟨hcs,henc,hB,hBn,hz.2.1,?_,?_⟩
  · exact hcounts.1.trans hr.2.2.2.2.2.1
  · exact hcounts.2.trans hr.2.2.2.2.2.2

#print axioms actual_source_consumer
end Qatlib.CalibratedSourceConsumerCandidate
