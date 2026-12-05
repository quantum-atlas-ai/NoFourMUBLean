import QatlibOpenQuestions.Concepts.ResolventCompiler.EqualHamiltonianCore
import QatlibOpenQuestions.Concepts.ResolventCompiler.GuardedSourceCompiler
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
OQ source-PR candidate. One whole-word AND lowering pays for the outer
equal-weight SELECT control. Source layout and known gates must be public;
the original source and its arbitrary completion remain query inputs.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.EqualHamiltonianLoweringCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate FreshKnownFactorsCandidate
open EqualHamiltonianCoreCandidate SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate

abbrev Spectators (S : Type) := Bool × (Bool × S)

def expandedEquiv {S H K I : Type} (e : S × (Bool × H) ≃ K × I) :
    Spectators S × (Bool × H) ≃ Middle K I :=
  composeEquiv (composeEquiv e (SkewSourceFrontCandidate.sourceLayout K I))
    (leftEquiv K Bool (Bool × I))

variable {S H K I : Type} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem expanded_query (e : S × (Bool × H) ≃ K × I) (C : Matrix (Bool × H) (Bool × H) ℂ) :
    EqualHamiltonianCoreCandidate.query ((layout e).apply C)=(layout (expandedEquiv e)).apply C := by
  change (layout (leftEquiv K Bool (Bool × I))).apply
    ((layout (SkewSourceFrontCandidate.sourceLayout K I)).apply ((layout e).apply C))=_
  rw [layout_comp_apply e (SkewSourceFrontCandidate.sourceLayout K I),layout_comp_apply]
  rfl

noncomputable def program (e : S × (Bool × H) ≃ K × I) (parity : I → Bool)
    (body : List (AdjointStep (K × I))) : List (AdjointStep (Extended (Spectators S × H))) :=
  loweredWord (expandedEquiv e) (word parity body)

noncomputable def frame (e : S × (Bool × H) ≃ K × I) (k : K) :
    Matrix (Extended (Spectators S × H)) (Bool × I) ℂ :=
  loweredFrame (expandedEquiv e)*EqualHamiltonianCoreCandidate.frame k

theorem lowered_consumer (e : S × (Bool × H) ≃ K × I) (parity : I → Bool)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep (K × I))) (hb : WellFormedAdjointCircuit body)
    (N : Matrix I I ℂ) (k : K)
    (henc : ProjectedUnitaryEncoding N (evaluate ((layout e).apply (controlOracle O)) body)
      (encodingFiber k) (encodingFiber k)) :
    WellFormedAdjointCircuit (program e parity body) ∧
      ProjectedUnitaryEncoding ((1/2 : ℝ) • (parallelOracle (J := Bool) N+KnownGramPortCandidate.block parity))
        (evaluate (loweredQuery (S := Spectators S) (controlOracle O)) (program e parity body))
        (frame e k) (frame e k) ∧
      adjointQueryCount (program e parity body)=adjointQueryCount body ∧
      adjointGateCount (program e parity body)=adjointGateCount body+2*adjointQueryCount body+5 := by
  have hw := word_wellFormed parity body hb
  have hl := loweredWord_semantics (expandedEquiv e) (word parity body) hw O hO
  have hm := word_compress ((layout e).apply (controlOracle O)) parity body k
  rw [henc.encoded,expanded_query] at hm
  have henc' : ProjectedUnitaryEncoding ((1/2 : ℝ) • (parallelOracle (J := Bool) N+KnownGramPortCandidate.block parity))
      (evaluate (loweredQuery (S := Spectators S) (controlOracle O)) (program e parity body))
      (frame e k) (frame e k) := by
    have hu : loweredQuery (S := Spectators S) (controlOracle O) ∈ Matrix.unitaryGroup _ ℂ := by
      rw [loweredQuery_eq]
      exact suppliedQuery_unitary _ (controlOracle_unitary (parallelOracle_unitary hO))
    have hi := Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hl.2.1
      (tagFrame_isIsometry false _ (encodingFiber_isIsometry (I := Bool × I) (k,false)))
    refine ⟨hl.1.evaluate_unitary hu,hi,hi,?_⟩
    exact (GuardedSourceCompilerCandidate.compress_intertwining _ hl.2.1
      (EqualHamiltonianCoreCandidate.frame k) _ _ hl.2.2.1).trans hm
  have hc := word_counts parity body
  refine ⟨hl.1,henc',hl.2.2.2.1.trans hc.1,?_⟩
  exact hl.2.2.2.2.trans (by rw [hc.1,hc.2]; omega)

#print axioms expanded_query
#print axioms lowered_consumer
end Qatlib.EqualHamiltonianLoweringCandidate
