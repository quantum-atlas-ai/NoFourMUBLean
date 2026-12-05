module

public import Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedQueryCircuit

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. Expand both separately charged prepared-oracle
interfaces into actual complete words. Literal adjoints reverse every
instruction, and nested preparation pays all data/input calls again. -/
set_option autoImplicit false
namespace Qatlib.PreparedWordExpansionCandidate
open Matrix Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.TrotterFormula.SuzukiFourth

variable {H : Type} [Fintype H] [DecidableEq H]

noncomputable def adjointStep : PreparedStep H → PreparedStep H
  | .gate V => .gate Vᴴ
  | .dataForward => .dataBackward
  | .dataBackward => .dataForward
  | .prepareForward => .prepareBackward
  | .prepareBackward => .prepareForward
noncomputable def adjointWord (cs : List (PreparedStep H)) := cs.reverse.map adjointStep

omit [Fintype H] [DecidableEq H] in
theorem adjoint_cons (c : PreparedStep H) (cs : List (PreparedStep H)) :
    adjointWord (c::cs)=adjointWord cs++[adjointStep c] := by
  simp only [adjointWord,List.reverse_cons,List.map_append,List.map_singleton]

theorem evaluate_adjoint (U B : Matrix H H ℂ) (cs : List (PreparedStep H)) :
    evaluatePrepared U B (adjointWord cs)=(evaluatePrepared U B cs)ᴴ := by
  induction cs with
  | nil => simp [adjointWord,evaluatePrepared]
  | cons c cs ih =>
    rw [adjoint_cons,evaluatePrepared_append,ih]
    cases c <;> simp [adjointStep,evaluatePrepared,preparedInstruction,Matrix.conjTranspose_mul]

theorem adjoint_valid (cs : List (PreparedStep H)) (h : PreparedCircuitValid cs) :
    PreparedCircuitValid (adjointWord cs) := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have hv := h d (List.mem_reverse.mp hd)
  cases d with
  | gate V => exact adjoint_unitary hv
  | dataForward => trivial
  | dataBackward => trivial
  | prepareForward => trivial
  | prepareBackward => trivial

omit [Fintype H] [DecidableEq H] in
theorem adjoint_counts (cs : List (PreparedStep H)) :
    preparedDataQueries (adjointWord cs)=preparedDataQueries cs ∧
      preparedInputQueries (adjointWord cs)=preparedInputQueries cs ∧
      preparedFixedGates (adjointWord cs)=preparedFixedGates cs := by
  induction cs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c cs ih =>
    rw [adjoint_cons]
    obtain ⟨hd,hi,hg⟩ := preparedCounts_append (adjointWord cs) [adjointStep c]
    rw [hd,hi,hg]
    cases c <;> simp [adjointStep,preparedDataQueries,preparedInputQueries,preparedFixedGates,
      ih.1,ih.2.1,ih.2.2]

noncomputable def step (data input : List (PreparedStep H)) : PreparedStep H → List (PreparedStep H)
  | .gate V => [.gate V]
  | .dataForward => data
  | .dataBackward => adjointWord data
  | .prepareForward => input
  | .prepareBackward => adjointWord input
noncomputable def expand (data input : List (PreparedStep H)) : List (PreparedStep H) → List (PreparedStep H)
  | [] => []
  | c::cs => step data input c++expand data input cs

theorem evaluate_expansion (U B : Matrix H H ℂ) (data input cs : List (PreparedStep H)) :
    evaluatePrepared U B (expand data input cs)=
      evaluatePrepared (evaluatePrepared U B data) (evaluatePrepared U B input) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [expand,evaluatePrepared_append,ih]
    cases c <;> simp [step,evaluatePrepared,preparedInstruction,evaluate_adjoint]

theorem step_valid (data input : List (PreparedStep H)) (hd : PreparedCircuitValid data)
    (hi : PreparedCircuitValid input) (c : PreparedStep H) (hc : PreparedInstructionValid c) :
    PreparedCircuitValid (step data input c) := by
  cases c with
  | gate V =>
    intro d hmem
    have he : d=PreparedStep.gate V := List.mem_singleton.mp hmem
    subst d
    exact hc
  | dataForward => exact hd
  | dataBackward => exact adjoint_valid data hd
  | prepareForward => exact hi
  | prepareBackward => exact adjoint_valid input hi

theorem expansion_valid (data input cs : List (PreparedStep H)) (hd : PreparedCircuitValid data)
    (hi : PreparedCircuitValid input) (hc : PreparedCircuitValid cs) :
    PreparedCircuitValid (expand data input cs) := by
  induction cs with
  | nil => intro c h; simp [expand] at h
  | cons c cs ih =>
    have hs := step_valid data input hd hi c (hc c (by simp))
    have ht := ih (fun d h => hc d (List.mem_cons_of_mem c h))
    intro d h
    rcases List.mem_append.mp h with h | h
    · exact hs d h
    · exact ht d h

omit [Fintype H] [DecidableEq H] in
theorem expansion_counts (data input cs : List (PreparedStep H)) :
    preparedDataQueries (expand data input cs)=
        preparedDataQueries cs*preparedDataQueries data+preparedInputQueries cs*preparedDataQueries input ∧
      preparedInputQueries (expand data input cs)=
        preparedDataQueries cs*preparedInputQueries data+preparedInputQueries cs*preparedInputQueries input ∧
      preparedFixedGates (expand data input cs)=preparedFixedGates cs+
        preparedDataQueries cs*preparedFixedGates data+preparedInputQueries cs*preparedFixedGates input := by
  have hd := adjoint_counts data
  have hi := adjoint_counts input
  induction cs with
  | nil => simp [expand,preparedDataQueries,preparedInputQueries,preparedFixedGates]
  | cons c cs ih =>
    obtain ⟨hq,hb,hg⟩ := preparedCounts_append (step data input c) (expand data input cs)
    simp only [expand,hq,hb,hg,ih.1,ih.2.1,ih.2.2]
    cases c <;> simp only [step,preparedDataQueries,preparedInputQueries,preparedFixedGates,
      hd.1,hd.2.1,hd.2.2,hi.1,hi.2.1,hi.2.2,Nat.add_mul] <;> refine ⟨?_,?_,?_⟩ <;> omega

#print axioms evaluate_adjoint
#print axioms adjoint_valid
#print axioms adjoint_counts
#print axioms evaluate_expansion
#print axioms expansion_valid
#print axioms expansion_counts
end Qatlib.PreparedWordExpansionCandidate
