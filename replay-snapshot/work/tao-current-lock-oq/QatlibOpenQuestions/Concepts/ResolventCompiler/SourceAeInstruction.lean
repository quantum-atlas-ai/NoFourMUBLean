module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.WiredAdjointWord
public import Qatlib.Concepts.AmplitudeCore.PreparedReadout.PreparedAmplitudeEstimation

@[expose] public section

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
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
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

/-! OQ local candidate. Preparation in amplitude estimation is the
unknown source, not a free known gate. Compile each retained access
label using the supplied controlled source and its literal adjoint.
Initialization uses two controlled queries for whole-space equality. -/
set_option autoImplicit false
namespace Qatlib.SourceAeInstructionCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def query (M : ℕ) (O : Matrix I I ℂ) := parallelOracle (J := Fin M) (controlOracle O)

theorem parallel_tensor {H L : Type} [_decidableH : DecidableEq H] [DecidableEq L]
    (O : Matrix H H ℂ) :
    parallelOracle (J := L) O=TensorGate (1 : Matrix L L ℂ) O := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [parallelOracle,select,tensorGate_apply,Matrix.one_apply]

omit [Fintype I] in
theorem query_eq (M : ℕ) (O : Matrix I I ℂ) : query M O=aeControlledGate M O := parallel_tensor _

omit [Fintype I] in
theorem query_adjoint (M : ℕ) (O : Matrix I I ℂ) : query M Oᴴ=(query M O)ᴴ := by
  simp only [query,parallelOracle,parallel_select_adjoint,controlOracle_adjoint]

noncomputable def initialWord (M : ℕ) : List (AdjointStep (Fin M × (Bool × I))) :=
  (parallelWiring (Fin M)).word (compileSelected [.forward] [.forward])

theorem initialize_evaluate (M : ℕ) (O : Matrix I I ℂ) :
    evaluate (query M O) (initialWord M)=
      TensorGate (1 : Matrix (Fin M) (Fin M) ℂ) (TensorGate (1 : Matrix Bool Bool ℂ) O) := by
  change evaluate ((parallelWiring (Fin M)).apply (controlOracle O))
    ((parallelWiring (Fin M)).word (compileSelected [.forward] [.forward]))=_
  rw [Wiring.word_evaluate,evaluate_compileSelected]
  simp only [evaluate,instructionMatrix,Matrix.mul_one,ite_self]
  change parallelOracle (J := Fin M) (parallelOracle (J := Bool) O)=_
  rw [parallel_tensor,parallel_tensor]

theorem initialize_valid (M : ℕ) : WellFormedAdjointCircuit (initialWord (I := I) M) := by
  apply Wiring.word_wellFormed
  exact compileSelected_wellFormed (by simp) (by simp)

theorem initialize_counts (M : ℕ) :
    adjointQueryCount (initialWord (I := I) M)=2 ∧ adjointGateCount (initialWord (I := I) M)=2 := by
  have h := (parallelWiring (Fin M)).word_counts (compileSelected (H := I) [.forward] [.forward])
  simpa [initialWord,queryCount_compileSelected,gateCount_compileSelected,adjointQueryCount,adjointGateCount] using h

noncomputable def step (M : ℕ) (j : I) (S : Finset I) :
    AEAccessStep (Fin M × (Bool × I)) → List (AdjointStep (Fin M × (Bool × I)))
  | .initialize => initialWord M
  | .prepareForward => [.forward]
  | .prepareBackward => [.backward]
  | .sourceReflection => [.gate (aeControlledGate M (ReflectionAbout (outerProduct (Ket j))))]
  | .mark => [.gate (aeControlledGate M (preparedMark S))]
  | .fixed U => [.gate U]

theorem step_action (M : ℕ) (O : Matrix I I ℂ) (j : I) (S : Finset I)
    (a : AEAccessStep (Fin M × (Bool × I))) (ψ : QState (Fin M × (Bool × I))) :
    ApplyGate (evaluate (query M O) (step M j S a)) ψ=
      Run (aeControlledGate M (preparedMark S)) [aeAccessInstruction M O j a] ψ := by
  cases a with
  | «initialize» => exact congrArg (fun U => ApplyGate U ψ) (initialize_evaluate M O)
  | prepareForward => simp [step,evaluate,instructionMatrix,aeAccessInstruction,Run,query_eq]
  | prepareBackward =>
    simp only [step,evaluate,instructionMatrix,Matrix.mul_one,aeAccessInstruction,Run]
    rw [← query_adjoint,query_eq]
  | sourceReflection => simp [step,evaluate,instructionMatrix,aeAccessInstruction,Run]
  | mark => simp [step,evaluate,instructionMatrix,aeAccessInstruction,Run]
  | fixed U => simp [step,evaluate,instructionMatrix,aeAccessInstruction,Run]

#print axioms initialize_evaluate
#print axioms initialize_valid
#print axioms initialize_counts
#print axioms step_action
end Qatlib.SourceAeInstructionCandidate
