module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.PreparedWordExpansion
public import QatlibOpenQuestions.Concepts.ResolventCompiler.WiredAdjointWord

@[expose] public section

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

/-! OQ local candidate. A full matrix wiring preserves both original
query interfaces and all old work in a prepared word. Unit-cost physical
access remains an obligation on the concrete spectator/reindex wiring. -/
set_option autoImplicit false
namespace Qatlib.PreparedWordWiringCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate

variable {H G : Type} [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]

noncomputable def step (w : Wiring H G) : PreparedStep H → PreparedStep G
  | .gate V => .gate (w.apply V)
  | .dataForward => .dataForward
  | .dataBackward => .dataBackward
  | .prepareForward => .prepareForward
  | .prepareBackward => .prepareBackward
noncomputable def word (w : Wiring H G) (cs : List (PreparedStep H)) := cs.map (step w)

theorem evaluate_word (w : Wiring H G) (U B : Matrix H H ℂ) (cs : List (PreparedStep H)) :
    evaluatePrepared (w.apply U) (w.apply B) (word w cs)=w.apply (evaluatePrepared U B cs) := by
  induction cs with
  | nil => simp [word,evaluatePrepared,w.one]
  | cons c cs ih =>
    simp only [word] at ih
    cases c <;> simp [word,step,evaluatePrepared,preparedInstruction,w.mul,w.adjoint,ih]

theorem word_valid (w : Wiring H G) (cs : List (PreparedStep H)) (h : PreparedCircuitValid cs) :
    PreparedCircuitValid (word w cs) := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have hv := h d hd
  cases d with
  | gate V => exact w.unitary V hv
  | dataForward => trivial
  | dataBackward => trivial
  | prepareForward => trivial
  | prepareBackward => trivial

theorem word_counts (w : Wiring H G) (cs : List (PreparedStep H)) :
    preparedDataQueries (word w cs)=preparedDataQueries cs ∧
      preparedInputQueries (word w cs)=preparedInputQueries cs ∧
      preparedFixedGates (word w cs)=preparedFixedGates cs := by
  induction cs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c cs ih =>
    simp only [word] at ih
    cases c <;> simp [word,step,preparedDataQueries,preparedInputQueries,preparedFixedGates,ih.1,ih.2.1,ih.2.2]

#print axioms evaluate_word
#print axioms word_valid
#print axioms word_counts
end Qatlib.PreparedWordWiringCandidate
