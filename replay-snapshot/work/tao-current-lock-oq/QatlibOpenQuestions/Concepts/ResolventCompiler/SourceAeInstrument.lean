import QatlibOpenQuestions.Concepts.ResolventCompiler.SourceAeCircuit
import QatlibOpenQuestions.Concepts.ResolventCompiler.PubliclyInitializedInstrument
import QatlibOpenQuestions.Concepts.ResolventCompiler.InstrumentOutputChannel
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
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
open Qatlib.Concepts.QuditTeleport.TeleportCore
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

/-! OQ local candidate. One source-query AE trial is an actual CP
instrument: reset every workspace register, execute the charged word,
measure the phase label, discard the test work and prepare a public
output basis state. Its law is the same circuit's AE Born marginal. -/
set_option autoImplicit false
namespace Qatlib.SourceAeInstrumentCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral SourceAeInstructionCandidate SourceAeCircuitCandidate

variable {I : Type} [Fintype I] [DecidableEq I] {N D : ℕ}

private theorem relabel_ket {H G : Type} [DecidableEq H] [DecidableEq G]
    (e : H ≃ G) (j : H) : relabelState e (Ket j)=Ket (e j) := by
  funext x
  simp [relabelState,Qatlib.Foundations.PureStateMath.Ket,Equiv.symm_apply_eq]

theorem word_unitary (M : ℕ) (hM : 0 < M) (O : Matrix I I ℂ)
    (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) :
    evaluate (query M O) (program M j S) ∈ Matrix.unitaryGroup _ ℂ :=
  (program_valid M hM j S).evaluate_unitary (parallelOracle_unitary (controlOracle_unitary hO))

noncomputable def readout (M : ℕ) (hM : 0 < M) (e : (Fin M × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) : Instrument (Fin M) N N :=
  (measuredInstrument (relabelGate e (evaluate (query M O) (program M j S)))
    (relabelGate_mem_unitary (word_unitary M hM O hO j S) e)).coarsen (fun i => (e.symm i).1)

theorem pure_readout (M : ℕ) (hM : 2 ≤ M) (e : (Fin M × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (z : Fin M) :
    instrumentProb (readout M (by omega) e O hO j S)
      (outerProduct (Ket (e (⟨0,by omega⟩,false,j)))) z=(aeLaw M O j S hO hM).prob z := by
  let ψ := TensorState (Ket (⟨0,by omega⟩ : Fin M)) (TensorState (Ket false) (Ket j))
  have hk : Ket (e (⟨0,by omega⟩,false,j))=relabelState e ψ := by
    simp only [ψ,tensorState_ket_ket,relabel_ket]
  rw [readout,instrumentProb_coarsen]
  simp_rw [instrumentProb_measured_pure,hk]
  change (∑ n ∈ Finset.univ.filter (fun n => (e.symm n).1=z),
    BornProb (ApplyGate (relabelGate e (evaluate (query M O) (program M j S))) (relabelState e ψ)) n)=_
  rw [applyGate_relabelGate]
  simp only [Finset.sum_filter,bornProb_relabelState]
  have he := e.symm.sum_comp (fun x => if x.1=z then BornProb (ApplyGate (evaluate (query M O) (program M j S)) ψ) x else 0)
  rw [he]
  simpa only [MeasureProb,Finset.sum_filter] using actual_law M hM O hO j S z

noncomputable def trial (M : ℕ) (hM : 0 < M) (e : (Fin M × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D) : Instrument (Fin M) D D :=
  PubliclyInitializedInstrumentCandidate.instrument
    (InstrumentOutputChannelCandidate.postprocess (readout M hM e O hO j S) (PublicBasisResetCandidate.channel out))
    (e (⟨0,hM⟩,false,j))

theorem trial_probability (M : ℕ) (hM : 2 ≤ M) (e : (Fin M × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (z : Fin M) :
    instrumentProb (trial M (by omega) e O hO j S out) ρ z=(aeLaw M O j S hO hM).prob z := by
  rw [trial,PubliclyInitializedInstrumentCandidate.probability _ _ _ hρ,InstrumentOutputChannelCandidate.probability]
  exact pure_readout M hM e O hO j S z

theorem trial_branch (M : ℕ) (hM : 2 ≤ M) (e : (Fin M × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)
    (X : Operator D) (z : Fin M) :
    (trial M (by omega) e O hO j S out).branch z X=
      Matrix.trace X • (((aeLaw M O j S hO hM).prob z : ℂ) • outerProduct (Ket out)) := by
  rw [trial,PubliclyInitializedInstrumentCandidate.branch,InstrumentOutputChannelCandidate.postprocess_def]
  change Matrix.trace X • (PublicBasisResetCandidate.channel out).map
    ((readout M _ e O hO j S).branch z (outerProduct (Ket (e (⟨0,by omega⟩,false,j)))))=_
  rw [PublicBasisResetCandidate.channel_apply,trace_branch_eq _ (outerProduct_posSemidef _) z,pure_readout]

#print axioms word_unitary
#print axioms pure_readout
#print axioms trial_probability
#print axioms trial_branch
end Qatlib.SourceAeInstrumentCandidate
