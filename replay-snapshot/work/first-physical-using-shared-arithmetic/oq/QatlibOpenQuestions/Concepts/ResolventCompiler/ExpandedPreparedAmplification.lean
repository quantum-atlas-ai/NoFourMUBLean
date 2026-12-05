module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.PreparedWordExpansion
public import QatlibOpenQuestions.Concepts.ResolventCompiler.PreparedBinaryBranch

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

/-! OQ local candidate. Prepared AA around a complete two-oracle prefix
is expanded into that prefix and its literal adjoint. The known success
mark is paid as a matrix macro, and no prefix is installed as a gate. -/
set_option autoImplicit false
namespace Qatlib.ExpandedPreparedAmplificationCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.TrotterFormula.SuzukiFourth PreparedWordExpansionCandidate

variable {H : Type} [Fintype H] [DecidableEq H]

noncomputable def program (j : H) (S : Finset H) (k : ℕ) (body : List (PreparedStep H)) :=
  expand [.gate (preparedMark S)] body (preparedAAWord j k)

theorem consumer (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (hB : B ∈ Matrix.unitaryGroup H ℂ) (body : List (PreparedStep H)) (hp : PreparedCircuitValid body)
    (j : H) (S : Finset H) (k : ℕ) :
    let A := evaluatePrepared U B body
    let cs := program j S k body
    PreparedCircuitValid cs ∧
      evaluatePrepared U B cs=evaluatePrepared (preparedMark S) A (preparedAAWord j k) ∧
      preparedDataQueries cs=(2*k+1)*preparedDataQueries body ∧
      preparedInputQueries cs=(2*k+1)*preparedInputQueries body ∧
      preparedFixedGates cs=(2*k+1)*preparedFixedGates body+2*k ∧
      evaluatePrepared U B (adjointWord cs)=(evaluatePrepared U B cs)ᴴ ∧
      preparedDataQueries (adjointWord cs)=(2*k+1)*preparedDataQueries body ∧
      preparedInputQueries (adjointWord cs)=(2*k+1)*preparedInputQueries body ∧
      preparedFixedGates (adjointWord cs)=(2*k+1)*preparedFixedGates body+2*k := by
  dsimp only
  have hA := hp.evaluate_unitary hU hB
  have hm := (prepared_aa_reflection_and_access (evaluatePrepared U B body) j S hA).1
  have hmark : PreparedCircuitValid ([.gate (preparedMark S)] : List (PreparedStep H)) := by
    intro c hc
    have he : c=PreparedStep.gate (preparedMark S) := List.mem_singleton.mp hc
    subst c
    exact hm
  obtain ⟨hw,hq,hi,hg,_,_⟩ := prepared_aa_separate_access_word (evaluatePrepared U B body) j S k hA
  have he : evaluatePrepared U B (program j S k body)=
      evaluatePrepared (preparedMark S) (evaluatePrepared U B body) (preparedAAWord j k) := by
    rw [program,evaluate_expansion]
    simp only [evaluatePrepared,preparedInstruction,Matrix.mul_one]
  have hn := expansion_counts [.gate (preparedMark S)] body (preparedAAWord j k)
  rw [hq,hi,hg] at hn
  simp only [preparedDataQueries,preparedInputQueries,preparedFixedGates,Nat.mul_zero,Nat.mul_one,Nat.zero_add] at hn
  have hfixed : preparedFixedGates (program j S k body)=(2*k+1)*preparedFixedGates body+2*k := by
    change preparedFixedGates (expand [.gate (preparedMark S)] body (preparedAAWord j k))=_
    omega
  refine ⟨expansion_valid _ _ _ hmark hp hw,he,hn.1,hn.2.1,hfixed,evaluate_adjoint _ _ _,?_,?_,?_⟩
  · exact (adjoint_counts _).1.trans hn.1
  · exact (adjoint_counts _).2.1.trans hn.2.1
  · exact (adjoint_counts _).2.2.trans hfixed

theorem binary_output (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (hB : B ∈ Matrix.unitaryGroup H ℂ) (body : List (PreparedStep H)) (hp : PreparedCircuitValid body)
    (j : H) (S : Finset H) (θ : ℝ) (k : ℕ) (hθ : 0 < θ) (hθ1 : θ < Real.pi/2)
    (hprob : MeasureProb (preparedAAState (evaluatePrepared U B body) j) S=(Real.sin θ)^2)
    (hs : 0 < ProjectiveBranchMass (Projector S) true
      (ApplyGate (evaluatePrepared U B (program j S k body)) (Ket j))) :
    ∃ φ : QState H, ProjectiveConditionalState (Projector S) true
        (ApplyGate (evaluatePrepared U B (program j S k body)) (Ket j))=some φ ∧
      Normalized φ ∧ outerProduct φ=staticLchsOutputDensity
        (Collapse (preparedAAState (evaluatePrepared U B body) j) S) := by
  have he := (consumer U B hU hB body hp j S k).2.1
  rw [he] at hs ⊢
  exact PreparedBinaryBranchCandidate.conditional_density _ j S θ k (hp.evaluate_unitary hU hB) hθ hθ1 hprob hs

#print axioms consumer
#print axioms binary_output
end Qatlib.ExpandedPreparedAmplificationCandidate
