import QatlibOpenQuestions.Concepts.ResolventCompiler.PreparedWordWiring
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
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

/-! OQ local candidate. Embed a complete adjoint data word in the
two-oracle language without adding an input-preparation call. Preserve
its actual evaluation, local gate validity and exact separate counters. -/
set_option autoImplicit false
namespace Qatlib.PreparedAdjointDataCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {H : Type} [Fintype H] [DecidableEq H]

noncomputable def program (cs : List (AdjointStep H)) := cs.map preparedOfAdjoint

theorem program_valid (cs : List (AdjointStep H)) (hc : WellFormedAdjointCircuit cs) :
    PreparedCircuitValid (program cs) := by
  intro c hmem
  exact preparedTrial_valid hc c (List.mem_append_left [PreparedStep.prepareForward (H := H)] hmem)

theorem program_evaluate (U B : Matrix H H ℂ) (cs : List (AdjointStep H)) :
    evaluatePrepared U B (program cs)=evaluate U cs := evaluatePrepared_map U B cs

omit [Fintype H] [DecidableEq H] in
theorem program_counts (cs : List (AdjointStep H)) :
    preparedDataQueries (program cs)=adjointQueryCount cs ∧
      preparedInputQueries (program cs)=0 ∧ preparedFixedGates (program cs)=adjointGateCount cs := by
  have h := preparedTrial_counts cs
  have ha := preparedCounts_append (program cs) [.prepareForward]
  change preparedDataQueries (program cs ++ [.prepareForward])=adjointQueryCount cs ∧
    preparedInputQueries (program cs ++ [.prepareForward])=1 ∧
    preparedFixedGates (program cs ++ [.prepareForward])=adjointGateCount cs at h
  rw [ha.1,ha.2.1,ha.2.2] at h
  simp only [preparedDataQueries,preparedInputQueries,preparedFixedGates,Nat.add_zero] at h
  exact ⟨h.1,by omega,h.2.2⟩

#print axioms program_valid
#print axioms program_evaluate
#print axioms program_counts
end Qatlib.PreparedAdjointDataCandidate
