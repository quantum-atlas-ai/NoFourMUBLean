import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicAmplificationCarry
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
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
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LinearLearning.ConcisePipeline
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

/-! OQ local candidate. Append a real next two-oracle word coherently to
an amplified prefix. Both query interfaces and every earlier flag are
lifted together; the whole prefix remains in the emitted instruction
list. The next decoded vector excludes all old rejected components. -/
set_option autoImplicit false
namespace Qatlib.PreparedCoherentContinuationCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate TwoFrameBridgeCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

noncomputable def carryWiring : Wiring H (PublicFramedAmplificationCandidate.Work H) :=
  doubledWiring.comp (parallelWiring Bool)

noncomputable def program (next : List (PreparedStep H))
    (prior : List (PreparedStep (PublicFramedAmplificationCandidate.Work H))) :=
  PreparedWordWiringCandidate.word carryWiring next ++ prior

theorem program_valid (next : List (PreparedStep H)) (hn : PreparedCircuitValid next)
    (prior : List (PreparedStep (PublicFramedAmplificationCandidate.Work H))) (hp : PreparedCircuitValid prior) :
    PreparedCircuitValid (program next prior) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact PreparedWordWiringCandidate.word_valid carryWiring next hn c hc
  · exact hp c hc

theorem program_counts (next : List (PreparedStep H))
    (prior : List (PreparedStep (PublicFramedAmplificationCandidate.Work H))) :
    preparedDataQueries (program next prior)=preparedDataQueries next+preparedDataQueries prior ∧
      preparedInputQueries (program next prior)=preparedInputQueries next+preparedInputQueries prior ∧
      preparedFixedGates (program next prior)=preparedFixedGates next+preparedFixedGates prior := by
  have hw := PreparedWordWiringCandidate.word_counts carryWiring next
  have ha := preparedCounts_append (PreparedWordWiringCandidate.word carryWiring next) prior
  rw [hw.1,hw.2.1,hw.2.2] at ha
  exact ha

theorem program_evaluate (U B : Matrix H H ℂ) (next : List (PreparedStep H))
    (prior : List (PreparedStep (PublicFramedAmplificationCandidate.Work H))) :
    evaluatePrepared (PublicFramedAmplificationCandidate.query U) (PublicFramedAmplificationCandidate.query B)
      (program next prior)=
      PublicFramedAmplificationCandidate.query (evaluatePrepared U B next)*
        evaluatePrepared (PublicFramedAmplificationCandidate.query U) (PublicFramedAmplificationCandidate.query B) prior := by
  change evaluatePrepared (carryWiring.apply U) (carryWiring.apply B) (program next prior)=_
  rw [program,evaluatePrepared_append,PreparedWordWiringCandidate.evaluate_word]
  rfl

theorem amplified_contract (R : Matrix H I ℂ) (hR : IsIsometry R)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body next : List (PreparedStep H)) (hb : PreparedCircuitValid body) (hn : PreparedCircuitValid next)
    (j : H) (k : ℕ) :
    let cs := program next (PublicFramedAmplificationCandidate.program R body j k)
    PreparedCircuitValid cs ∧
      preparedDataQueries cs=preparedDataQueries next+(2*k+1)*preparedDataQueries body ∧
      preparedInputQueries cs=preparedInputQueries next+(2*k+1)*preparedInputQueries body ∧
      preparedFixedGates cs=preparedFixedGates next+(2*k+1)*(preparedFixedGates body+2)+2*k := by
  try dsimp only
  have ha := PublicFramedAmplificationCandidate.consumer R hR U B hU hB body hb j k
  have hc := program_counts next (PublicFramedAmplificationCandidate.program R body j k)
  rw [ha.2.1,ha.2.2.1,ha.2.2.2.1] at hc
  exact ⟨program_valid next hn _ ha.1,hc.1,hc.2.1,hc.2.2.trans (Nat.add_assoc _ _ _).symm⟩

theorem amplified_decoded (L R : Matrix H I ℂ) (hR : IsIsometry R)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body next : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (k : ℕ) :
    ∃ b : ℂ, (PublicFramedAmplificationCandidate.outputFrame L)ᴴ *ᵥ
      ApplyGate (evaluatePrepared (PublicFramedAmplificationCandidate.query U) (PublicFramedAmplificationCandidate.query B)
        (program next (PublicFramedAmplificationCandidate.program R body j k))) (Qatlib.Foundations.PureStateMath.Ket (Sum.inl (false,j)))=
      b • (compress L (evaluatePrepared U B next) R *ᵥ
        (Rᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j)) := by
  obtain ⟨b,hray⟩ := PublicAmplificationRayCandidate.public_ray R hR U B hU hB body hb j k
  refine ⟨b,?_⟩
  rw [program_evaluate]
  change _ *ᵥ ((_ * _) *ᵥ _)=_
  rw [← Matrix.mulVec_mulVec]
  exact PublicAmplificationCarryCandidate.next_decoded _ L R _ _ b hray

#print axioms program_valid
#print axioms program_counts
#print axioms program_evaluate
#print axioms amplified_contract
#print axioms amplified_decoded
end Qatlib.PreparedCoherentContinuationCandidate
