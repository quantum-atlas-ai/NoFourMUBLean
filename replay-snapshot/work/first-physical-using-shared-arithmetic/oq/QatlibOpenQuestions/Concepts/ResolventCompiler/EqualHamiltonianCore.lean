import QatlibOpenQuestions.Concepts.ResolventCompiler.RawStructuredLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.KnownGramPort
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
OQ source-PR candidate. An equal-weight Hamiltonian LCU before balancing.
The logical Hamiltonian branch is a spectator of the unamplified source;
the Gram port has a separate flag. No variable-weight preparation is used.
The outer source control is explicit and must subsequently be lowered.
-/
set_option autoImplicit false
namespace Qatlib.EqualHamiltonianCoreCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate FreshKnownFactorsCandidate
open CompletedSignalCandidate SkewSourceFrontCandidate

abbrev Middle (K I : Type) := (K × Bool) × (Bool × I)
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

noncomputable def driftWord (body : List (AdjointStep (K × I))) : List (AdjointStep (Middle K I)) :=
  (leftWiring (K := Bool)).word (liftWiring.word body)

noncomputable def gramWord (parity : I → Bool) : List (AdjointStep (Middle K I)) :=
  [.gate (independentLiftRight (KnownGramPortCandidate.port parity))]

noncomputable def query (Q : Matrix (K × I) (K × I) ℂ) : Matrix (Middle K I) (Middle K I) ℂ :=
  (leftWiring (K := Bool)).apply (liftWiring.apply Q)

noncomputable def word (parity : I → Bool) (body : List (AdjointStep (K × I))) :
    List (AdjointStep (Bool × Middle K I)) :=
  [.gate (prepareRegister (I := Middle K I) labelPrepare)ᴴ] ++
    compileSelected (gramWord parity) (driftWord body) ++
    [.gate (prepareRegister (I := Middle K I) labelPrepare)]

noncomputable def frame (k : K) : Matrix (Bool × Middle K I) (Bool × I) ℂ :=
  tagFrame false (encodingFiber (k,false))

theorem word_evaluate (Q : Matrix (K × I) (K × I) ℂ) (parity : I → Bool)
    (body : List (AdjointStep (K × I))) :
    evaluate (controlOracle (query Q)) (word parity body)=
      (prepareRegister labelPrepare)ᴴ*
        averageCircuit (evaluate (query Q) (gramWord parity)) (evaluate (query Q) (driftWord body))*
        prepareRegister labelPrepare := by
  simp only [word,evaluate_append,evaluate,instructionMatrix,Matrix.mul_one,evaluate_compileSelected,averageCircuit]

theorem word_counts (parity : I → Bool) (body : List (AdjointStep (K × I))) :
    adjointQueryCount (word parity body)=adjointQueryCount body ∧
      adjointGateCount (word parity body)=adjointGateCount body+5 := by
  have h₁ := (liftWiring (K := K) (I := I)).word_counts body
  have h₂ := (leftWiring (K := Bool)).word_counts (liftWiring.word body)
  simp [word,gramWord,driftWord,queryCount_compileSelected,gateCount_compileSelected,
    adjointQueryCount,adjointGateCount,h₂.1,h₂.2,h₁.1,h₁.2]
  omega

theorem word_wellFormed (parity : I → Bool) (body : List (AdjointStep (K × I)))
    (hb : WellFormedAdjointCircuit body) : WellFormedAdjointCircuit (word parity body) := by
  have hd := (leftWiring (K := Bool)).word_wellFormed _ (liftWiring.word_wellFormed body hb)
  have hg : WellFormedAdjointCircuit (gramWord (K := K) parity) := by
    simpa [gramWord] using! independentLiftRight_unitary (J := K) (KnownGramPortCandidate.port_unitary parity)
  have hp := prepareRegister_unitary (I := Middle K I) labelPrepare_unitary
  have hl : WellFormedAdjointCircuit ([.gate (prepareRegister labelPrepare)ᴴ] : List (AdjointStep (Bool × Middle K I))) := by
    simpa using! adjoint_unitary hp
  have hr : WellFormedAdjointCircuit ([.gate (prepareRegister labelPrepare)] : List (AdjointStep (Bool × Middle K I))) := by
    simpa using! hp
  exact (hl.append (compileSelected_wellFormed hg hd)).append hr

theorem word_compress (Q : Matrix (K × I) (K × I) ℂ) (parity : I → Bool)
    (body : List (AdjointStep (K × I))) (k : K) :
    compress (frame k) (evaluate (controlOracle (query Q)) (word parity body)) (frame k)=
      (1/2 : ℝ) • (parallelOracle (J := Bool)
        (compress (encodingFiber k) (evaluate Q body) (encodingFiber k))+KnownGramPortCandidate.block parity) := by
  rw [word_evaluate]
  have he (M : Matrix (Bool × Middle K I) (Bool × Middle K I) ℂ) :
      compress (frame k) ((prepareRegister labelPrepare)ᴴ*M*prepareRegister labelPrepare) (frame k)=
        compress (averageFrame (encodingFiber (k,false))) M (averageFrame (encodingFiber (k,false))) := by
    calc
      _ = compress (prepareRegister labelPrepare*frame k) M (prepareRegister labelPrepare*frame k) := by
        simp only [compress]
        erw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
        rfl
      _ = _ := by unfold frame; erw [label_prepare_frame]
  rw [he,averageCircuit_compress]
  have hd : compress (encodingFiber (k,false)) (evaluate (query Q) (driftWord body)) (encodingFiber (k,false))=
      parallelOracle (J := Bool) (compress (encodingFiber k) (evaluate Q body) (encodingFiber k)) := by
    rw [driftWord,query,Wiring.word_evaluate,leftWiring_apply]
    have hh : compress (encodingFiber (k,false)) (independentLiftLeft
        (evaluate (liftWiring.apply Q) (liftWiring.word body))) (encodingFiber (k,false))=
        compress (encodingFiber k) (evaluate (liftWiring.apply Q) (liftWiring.word body)) (encodingFiber k) := by
      ext i j
      simp [compress_encodingFiber_eq,independentLiftLeft]
    rw [hh,Wiring.word_evaluate,lift_compress,parallelOracle_eq_kronecker]
    rfl
  have hg : compress (encodingFiber (k,false)) (evaluate (query Q) (gramWord parity)) (encodingFiber (k,false))=
      KnownGramPortCandidate.block parity := by
    simp only [gramWord,evaluate,instructionMatrix,Matrix.mul_one]
    have hh : compress (encodingFiber (k,false)) (independentLiftRight (KnownGramPortCandidate.port parity))
        (encodingFiber (k,false))=compress (encodingFiber false) (KnownGramPortCandidate.port parity) (encodingFiber false) := by
      ext i j
      simp [compress_encodingFiber_eq,independentLiftRight]
    exact hh.trans (KnownGramPortCandidate.port_corner parity)
  rw [hd,hg]
  ext i j
  norm_num [Matrix.smul_apply,Complex.real_smul]
  ring

#print axioms word_counts
#print axioms word_compress
end Qatlib.EqualHamiltonianCoreCandidate
