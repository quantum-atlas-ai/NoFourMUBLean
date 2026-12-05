import QatlibOpenQuestions.Concepts.ResolventCompiler.PreparedAdjointData
import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicAmplificationCarry
import QatlibOpenQuestions.Concepts.ResolventCompiler.SharedSourceLayout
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

/-! OQ local candidate. A data-only adjoint word is lifted over the
first balancing flag. Its true tagged corner is the original complete
word corner, and no extra preparation interface is inserted. -/
set_option autoImplicit false
namespace Qatlib.TaggedPreparedAdjointCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

noncomputable def program (cs : List (AdjointStep H)) :=
  PreparedWordWiringCandidate.word (parallelWiring Bool) (PreparedAdjointDataCandidate.program cs)

theorem program_valid (cs : List (AdjointStep H)) (hc : WellFormedAdjointCircuit cs) :
    PreparedCircuitValid (program cs) :=
  PreparedWordWiringCandidate.word_valid (parallelWiring Bool) _ (PreparedAdjointDataCandidate.program_valid cs hc)

theorem program_counts (cs : List (AdjointStep H)) :
    preparedDataQueries (program cs)=adjointQueryCount cs ∧
      preparedInputQueries (program cs)=0 ∧ preparedFixedGates (program cs)=adjointGateCount cs := by
  have h := PreparedWordWiringCandidate.word_counts (parallelWiring Bool) (PreparedAdjointDataCandidate.program cs)
  have hn := PreparedAdjointDataCandidate.program_counts cs
  rw [hn.1,hn.2.1,hn.2.2] at h
  exact h

theorem program_evaluate (U B : Matrix H H ℂ) (cs : List (AdjointStep H)) :
    evaluatePrepared (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B) (program cs)=
      parallelOracle (J := Bool) (evaluate U cs) := by
  change evaluatePrepared ((parallelWiring Bool).apply U) ((parallelWiring Bool).apply B) (program cs)=_
  rw [program,PreparedWordWiringCandidate.evaluate_word,PreparedAdjointDataCandidate.program_evaluate]
  rfl

theorem tagged_corner (L R : Matrix H I ℂ) (U : Matrix H H ℂ) :
    compress (tagFrame false L) (parallelOracle (J := Bool) U) (tagFrame false R)=compress L U R := by
  let E := encodingFiber (I := H) false
  have he : Eᴴ*parallelOracle (J := Bool) U*E=U := by
    erw [Matrix.mul_assoc,SharedSourceLayoutCandidate.parallel_fiber,← Matrix.mul_assoc,
      show Eᴴ*E=1 from encodingFiber_isIsometry false,Matrix.one_mul]
  rw [← PublicAmplificationCarryCandidate.fiber_tag L,← PublicAmplificationCarryCandidate.fiber_tag R]
  change compress (E*L) (parallelOracle (J := Bool) U) (E*R)=_
  unfold compress
  erw [Matrix.conjTranspose_mul]
  calc
    _ = Lᴴ*(Eᴴ*parallelOracle (J := Bool) U*E)*R := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [he]

theorem program_corner (L R : Matrix H I ℂ) (U B : Matrix H H ℂ) (cs : List (AdjointStep H)) :
    compress (tagFrame false L)
      (evaluatePrepared (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B) (program cs))
      (tagFrame false R)=compress L (evaluate U cs) R := by
  rw [program_evaluate,tagged_corner]

#print axioms program_valid
#print axioms program_counts
#print axioms program_evaluate
#print axioms tagged_corner
#print axioms program_corner
end Qatlib.TaggedPreparedAdjointCandidate
