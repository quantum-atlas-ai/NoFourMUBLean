import QatlibOpenQuestions.Concepts.ResolventCompiler.FixedHamiltonianLCU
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
OQ source-PR candidate. The Gram flag, factor flags, original work and logical
Hamiltonian branch stay distinct. This module constructs the controlled-query
LCU and then lowers its one additional unknown control using a concrete source
layout. It does not assume the source word is a free known unitary.
-/
set_option autoImplicit false
namespace Qatlib.HamiltonianFromSkewWordCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate FreshKnownFactorsCandidate
open FiniteBalanceFactorsCandidate SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate

abbrev DriftWork (K : Type) := Bool × (K × Bool)
abbrev Work (K : Type) := DriftWork K × Bool
abbrev Middle (K I : Type) := Work K × (Bool × I)

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

noncomputable def driftWord (cs : ℚ × ℚ) (parity : I → Bool) (body : List (AdjointStep (K × I))) :
    List (AdjointStep (Middle K I)) :=
  (leftWiring (K := Bool)).word (SharedSkewDriftCandidate.program cs parity body)

noncomputable def gramWord (parity : I → Bool) : List (AdjointStep (Middle K I)) :=
  [.gate (independentLiftRight (KnownGramPortCandidate.port parity))]

noncomputable def middleQuery (Q : Matrix (K × I) (K × I) ℂ) : Matrix (Middle K I) (Middle K I) ℂ :=
  (leftWiring (K := Bool)).apply (SharedSkewDriftCandidate.query Q)

noncomputable def word (cs : ℚ × ℚ) (parity : I → Bool) (body : List (AdjointStep (K × I))) :
    List (AdjointStep (Bool × Middle K I)) :=
  FixedHamiltonianLCUCandidate.word (gramWord parity) (driftWord cs parity body)

def middleSeed (k : K) : Work K := (SharedSkewDriftCandidate.seed k,false)

noncomputable def target (c : ℚ) (parity : I → Bool) (N : Matrix I I ℂ) :
    Matrix (Bool × I) (Bool × I) ℂ :=
  (25/169 : ℝ) • KnownGramPortCandidate.block parity+
    (144/169 : ℝ) • SharedSkewDriftCandidate.paired
      (diagonalFactor c (fun i => !(parity i))*N*diagonalFactor c parity)

theorem middle_consumer (cs : ℚ × ℚ) (hcs : cs.1^2+cs.2^2=1) (parity : I → Bool)
    (Q : Matrix (K × I) (K × I) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (K × I) ℂ)
    (body : List (AdjointStep (K × I))) (hb : WellFormedAdjointCircuit body)
    (N : Matrix I I ℂ) (hN : Nᴴ= -N) (k : K)
    (henc : ProjectedUnitaryEncoding N (evaluate Q body) (encodingFiber k) (encodingFiber k)) :
    WellFormedAdjointCircuit (word cs parity body) ∧
      ProjectedUnitaryEncoding (target cs.1 parity N)
        (evaluate (controlOracle (middleQuery Q)) (word cs parity body))
        (tagFrame false (encodingFiber (middleSeed k))) (tagFrame false (encodingFiber (middleSeed k))) ∧
      adjointQueryCount (word cs parity body)=adjointQueryCount body ∧
      adjointGateCount (word cs parity body)=adjointGateCount body+7 := by
  have hs := SharedSkewDriftCandidate.shared_drift_consumer cs hcs parity Q hQ body hb N hN k henc
  have hd := (leftWiring (K := Bool)).word_wellFormed _ hs.1
  have hg : WellFormedAdjointCircuit (gramWord (K := K) parity) := by
    simpa [gramWord] using
      independentLiftRight_unitary (J := DriftWork K) (KnownGramPortCandidate.port_unitary parity)
  have hw := FixedHamiltonianLCUCandidate.word_wellFormed _ _ hg hd
  have hdc : compress (encodingFiber (middleSeed k)) (evaluate (middleQuery Q) (driftWord cs parity body))
      (encodingFiber (middleSeed k))=SharedSkewDriftCandidate.paired
        (diagonalFactor cs.1 (fun i => !(parity i))*N*diagonalFactor cs.1 parity) := by
    rw [driftWord,middleQuery,Wiring.word_evaluate,leftWiring_apply]
    have he : compress (encodingFiber (middleSeed k))
        (independentLiftLeft (evaluate (SharedSkewDriftCandidate.query Q) (SharedSkewDriftCandidate.program cs parity body)))
        (encodingFiber (middleSeed k))=
        compress (encodingFiber (SharedSkewDriftCandidate.seed k))
          (evaluate (SharedSkewDriftCandidate.query Q) (SharedSkewDriftCandidate.program cs parity body))
          (encodingFiber (SharedSkewDriftCandidate.seed k)) := by
      ext i j
      simp [compress_encodingFiber_eq,independentLiftLeft,middleSeed]
    exact he.trans hs.2.1.encoded
  have hgc : compress (encodingFiber (middleSeed k)) (evaluate (middleQuery Q) (gramWord parity))
      (encodingFiber (middleSeed k))=KnownGramPortCandidate.block parity := by
    simp only [gramWord,evaluate,instructionMatrix,Matrix.mul_one]
    have he : compress (encodingFiber (middleSeed k))
        (independentLiftRight (KnownGramPortCandidate.port parity)) (encodingFiber (middleSeed k))=
        compress (encodingFiber false) (KnownGramPortCandidate.port parity) (encodingFiber false) := by
      ext i j
      simp [compress_encodingFiber_eq,independentLiftRight,middleSeed]
    exact he.trans (KnownGramPortCandidate.port_corner parity)
  have hmid : middleQuery Q ∈ Matrix.unitaryGroup (Middle K I) ℂ :=
    leftWiring.unitary _ (rightWiring.unitary _ (leftWiring.unitary _ (SkewSourceFrontCandidate.liftWiring.unitary Q hQ)))
  have he : ProjectedUnitaryEncoding (target cs.1 parity N)
      (evaluate (controlOracle (middleQuery Q)) (word cs parity body))
      (tagFrame false (encodingFiber (middleSeed k))) (tagFrame false (encodingFiber (middleSeed k))) := by
    refine ⟨hw.evaluate_unitary (controlOracle_unitary hmid),
      tagFrame_isIsometry _ _ (encodingFiber_isIsometry _),
      tagFrame_isIsometry _ _ (encodingFiber_isIsometry _),?_⟩
    rw [word,FixedHamiltonianLCUCandidate.word_compress,hdc,hgc]
    rfl
  have hc := FixedHamiltonianLCUCandidate.word_counts (gramWord (K := K) parity) (driftWord cs parity body)
  have hdcounts := (leftWiring (K := Bool)).word_counts (SharedSkewDriftCandidate.program cs parity body)
  have hdq : adjointQueryCount (driftWord cs parity body)=adjointQueryCount body :=
    hdcounts.1.trans hs.2.2.1
  have hdg : adjointGateCount (driftWord cs parity body)=adjointGateCount body+2 :=
    hdcounts.2.trans hs.2.2.2.1
  have hgcounts : adjointQueryCount (gramWord (K := K) parity)=0 ∧
      adjointGateCount (gramWord (K := K) parity)=1 := by
    simp [gramWord,adjointQueryCount,adjointGateCount]
  refine ⟨hw,he,?_,?_⟩
  · exact hc.1.trans (by rw [hgcounts.1,zero_add,hdq])
  · exact hc.2.trans (by rw [hgcounts.2,hdg]; omega)

#print axioms middle_consumer
end Qatlib.HamiltonianFromSkewWordCandidate
