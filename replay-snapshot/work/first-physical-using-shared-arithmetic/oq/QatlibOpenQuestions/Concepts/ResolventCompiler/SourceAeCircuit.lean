import QatlibOpenQuestions.Concepts.ResolventCompiler.SourceAeInstruction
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

/-! OQ local candidate. The actual amplitude-estimation word uses only
charged controlled-source queries and public gates. Compilation reverses
execution order into operator-product order. Its full output and Born
law equal the pinned prepared-AE circuit; source calls are re-counted. -/
set_option autoImplicit false
namespace Qatlib.SourceAeCircuitCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate SourceAeInstructionCandidate

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def compile (M : ℕ) (j : I) (S : Finset I) :
    List (AEAccessStep (Fin M × (Bool × I))) → List (AdjointStep (Fin M × (Bool × I)))
  | [] => []
  | a :: as => compile M j S as ++ step M j S a

theorem compile_append (M : ℕ) (j : I) (S : Finset I)
    (as bs : List (AEAccessStep (Fin M × (Bool × I)))) :
    compile M j S (as++bs)=compile M j S bs++compile M j S as := by
  induction as with
  | nil => simp [compile]
  | cons a as ih => simp only [List.cons_append,compile,ih,List.append_assoc]

theorem compile_action (M : ℕ) (O : Matrix I I ℂ) (j : I) (S : Finset I)
    (as : List (AEAccessStep (Fin M × (Bool × I)))) (ψ : QState (Fin M × (Bool × I))) :
    ApplyGate (evaluate (query M O) (compile M j S as)) ψ=
      Run (aeControlledGate M (preparedMark S)) (as.map (aeAccessInstruction M O j)) ψ := by
  induction as generalizing ψ with
  | nil => simp [compile,evaluate,ApplyGate]
  | cons a as ih =>
    rw [compile,evaluate_append,applyGate_mul,step_action,ih]
    cases a <;> rfl

private theorem controlled_unitary (M : ℕ) (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    aeControlledGate M U ∈ Matrix.unitaryGroup _ ℂ :=
  tensorGate_unitary (Submonoid.one_mem _) (controlOracle_unitary hU)

theorem expanded_valid (M : ℕ) (j : I) (S : Finset I) (C : Circuit (Fin M × (Bool × I)))
    (hC : IsUnitaryCircuit C) : WellFormedAdjointCircuit (compile M j S (C.flatMap expandAEAccess)) := by
  have hm := controlled_unitary M (preparedMark S)
    (prepared_aa_reflection_and_access (1 : Matrix I I ℂ) j S (Submonoid.one_mem _)).1
  have hr := controlled_unitary M (ReflectionAbout (outerProduct (Ket j)))
    (outerProduct_reflection_unitary (normalized_ket j))
  induction C with
  | nil => simp [compile]
  | cons c C ih =>
    cases c with
    | gate U =>
      have hh := (isUnitaryCircuit_gate U C).mp hC
      simp [List.flatMap_cons,expandAEAccess,compile,step,ih hh.2,hh.1]
    | query =>
      have ht := ih (by simpa using hC)
      simp [List.flatMap_cons,expandAEAccess,compile,step,ht,hm,hr]

theorem expanded_counts (M : ℕ) (j : I) (S : Finset I) (C : Circuit (Fin M × (Bool × I))) :
    adjointQueryCount (compile M j S (C.flatMap expandAEAccess))=2*QueryCount C ∧
      adjointGateCount (compile M j S (C.flatMap expandAEAccess))=2*QueryCount C+GateCount C := by
  induction C with
  | nil => simp [compile,adjointQueryCount,adjointGateCount]
  | cons c C ih =>
    cases c <;> simp [List.flatMap_cons,expandAEAccess,compile,step,
      adjointQueryCount,adjointGateCount,ih] <;> omega

noncomputable def program (M : ℕ) (j : I) (S : Finset I) := compile M j S (aeAccessWord (I := I) M)

theorem program_valid (M : ℕ) (hM : 0 < M) (j : I) (S : Finset I) :
    WellFormedAdjointCircuit (program M j S) := by
  have hc := (counted_offgrid_qpe_clean_flag M hM (1 : Matrix I I ℂ) (Ket j)).2.2.2
  exact (expanded_valid M j S _ hc).append (initialize_valid M)

theorem program_counts (M : ℕ) (hM : 0 < M) (j : I) (S : Finset I) :
    adjointQueryCount (program M j S)=2*M ∧ adjointGateCount (program M j S)=4*M := by
  have hc := (counted_offgrid_qpe_clean_flag M hM (1 : Matrix I I ℂ) (Ket j)).2
  have ht := expanded_counts M j S (countedPhaseCircuit M)
  simp only [program,aeAccessWord,compile,step,adjointQueryCount_append,adjointGateCount_append,
    (initialize_counts (I := I) M).1,(initialize_counts (I := I) M).2,ht.1,ht.2,hc.1,hc.2.1]
  omega

theorem actual_output (M : ℕ) (hM : 0 < M) (O : Matrix I I ℂ) (j : I) (S : Finset I) :
    ApplyGate (evaluate (query M O) (program M j S))
      (TensorState (Ket (⟨0,hM⟩ : Fin M)) (TensorState (Ket false) (Ket j)))=
        phaseFlagEmbed M (qpeOutput M (preparedAAIterate O j S) (preparedAAState O j)) := by
  rw [program,compile_action]
  exact countedAE_output M hM O j S

theorem actual_law (M : ℕ) (hM : 2 ≤ M) (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) (z : Fin M) :
    MeasureProb (ApplyGate (evaluate (query M O) (program M j S))
      (TensorState (Ket (⟨0,by omega⟩ : Fin M)) (TensorState (Ket false) (Ket j))))
      (Finset.univ.filter (fun p => p.1=z))=(aeLaw M O j S hO hM).prob z := by
  rw [program,compile_action]
  rfl

#print axioms compile_action
#print axioms program_valid
#print axioms program_counts
#print axioms actual_output
#print axioms actual_law
end Qatlib.SourceAeCircuitCandidate
