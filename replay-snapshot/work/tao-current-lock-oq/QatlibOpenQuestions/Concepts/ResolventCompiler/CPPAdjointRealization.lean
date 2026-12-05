module

public import Qatlib.Concepts.QspSimulation.WordModel.CPPAdjointDefs
public import QatlibOpenQuestions.Concepts.ResolventCompiler.ComplementSquareRootPolynomial

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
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
/-!
CPPAdjointRealization: generic candidate retained in the OQ source PR for Dev review.
Real phases are chosen independently of the unknown input, but finite phase
production is not certified. Projector, frame and finishing-gate synthesis
remain paid public macro obligations. Controlled source access, when used,
is explicitly supplied; it is not obtained from an uncontrolled black box.
-/
set_option autoImplicit false
namespace Qatlib.CPPAdjointRealizationCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open scoped Kronecker
open scoped Matrix.Norms.L2Operator

theorem data_adjoint {L H : Type} [DecidableEq L] [DecidableEq H]
    (U : Matrix H H ℂ) :
    (cppDataOracle (J := L) U)ᴴ = cppDataOracle (J := L) Uᴴ := by
  simp only [cppDataOracle, parallelOracle_adjoint, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

theorem instruction_realization {L H : Type} [_finiteL : Fintype L] [DecidableEq L]
    [_finiteH : Fintype H] [DecidableEq H] (U P Q : Matrix H H ℂ) (s : CPPStep L) :
    instructionMatrix (cppDataOracle U) (cppAdjointStep P Q s) = cppInstruction U P Q s := by
  cases s with
  | projectorP => rfl
  | projectorQ => rfl
  | forward => rfl
  | backward => exact data_adjoint U
  | phase f => rfl

theorem word_evaluate {L H : Type} [Fintype L] [DecidableEq L]
    [Fintype H] [DecidableEq H] (U P Q : Matrix H H ℂ) (cs : List (CPPStep L)) :
    evaluate (cppDataOracle U) (cppAdjointWord P Q cs) = cppEvaluate U P Q cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change instructionMatrix (cppDataOracle U) (cppAdjointStep P Q c) *
      evaluate (cppDataOracle U) (cppAdjointWord P Q cs) = _
    rw [instruction_realization, ih]
    rfl

theorem word_counts {L H : Type} [DecidableEq L] [DecidableEq H]
    (P Q : Matrix H H ℂ) (cs : List (CPPStep L)) :
    adjointQueryCount (cppAdjointWord P Q cs) = (cppCounts cs).1 ∧
      adjointGateCount (cppAdjointWord P Q cs) =
        (cppCounts cs).2.1 + (cppCounts cs).2.2.1 + (cppCounts cs).2.2.2 := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    simp only [cppAdjointWord] at ih ⊢
    cases c <;> simp [cppAdjointStep, cppCounts, adjointQueryCount, adjointGateCount,
      ih.1, ih.2] <;> omega

theorem word_wellFormed {L H : Type} [Fintype L] [DecidableEq L]
    [Fintype H] [DecidableEq H] (P Q : Matrix H H ℂ)
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (cs : List (CPPStep L)) : WellFormedAdjointCircuit (cppAdjointWord P Q cs) := by
  have hs (s : CPPStep L) : cppInstruction (1 : Matrix H H ℂ) P Q s ∈
      Matrix.unitaryGroup (L × (Bool × H)) ℂ := by
    have h := cppEvaluate_unitary (Submonoid.one_mem (Matrix.unitaryGroup H ℂ)) hP hQ [s]
    simpa only [cppEvaluate, Matrix.mul_one] using h
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    cases c <;> simp only [cppAdjointWord, List.map_cons, cppAdjointStep,
      WellFormedAdjointCircuit.gate_cons_iff, WellFormedAdjointCircuit.forward_cons_iff,
      WellFormedAdjointCircuit.backward_cons_iff] at ih ⊢
    · exact ⟨hs .projectorP, ih⟩
    · exact ⟨hs .projectorQ, ih⟩
    · exact ih
    · exact ih
    · exact ⟨hs (.phase _), ih⟩

theorem compiled_counts {L H : Type} [DecidableEq L] [DecidableEq H]
    (P Q : Matrix H H ℂ) (fs : List (L → ℝ)) :
    adjointQueryCount (cppAdjointWord P Q (cppCompile fs)) = fs.length ∧
      adjointGateCount (cppAdjointWord P Q (cppCompile fs)) = 3 * fs.length := by
  have hh := word_counts P Q (cppCompile fs)
  rw [cppCompile_counts] at hh
  refine ⟨hh.1, ?_⟩
  dsimp only at hh
  omega

theorem source_word_evaluate {H : Type} [Fintype H] [DecidableEq H]
    (U P Q : Matrix H H ℂ) (Φ : List ℝ) :
    evaluate (cppDataOracle (J := Bool) U) (sourceCppAdjointWord P Q Φ) =
      sourceRealWord U P Q Φ := by
  unfold sourceCppAdjointWord sourceRealWord
  split
  · exact word_evaluate U P Q _
  · rw [evaluate_swapQueries, data_adjoint, word_evaluate, cppEvaluate_swapData]

theorem source_word_counts {H : Type} [DecidableEq H]
    (P Q : Matrix H H ℂ) (Φ : List ℝ) :
    adjointQueryCount (sourceCppAdjointWord P Q Φ) = Φ.length ∧
      adjointGateCount (sourceCppAdjointWord P Q Φ) = 3 * Φ.length := by
  unfold sourceCppAdjointWord
  split
  · simpa only [sourceRealFamily, List.length_map] using compiled_counts P Q (sourceRealFamily Φ)
  · rw [adjointQueryCount_swapQueries, adjointGateCount_swapQueries]
    simpa only [sourceRealFamily, List.length_map] using compiled_counts Q P (sourceRealFamily Φ)

theorem source_word_wellFormed {H : Type} [Fintype H] [DecidableEq H]
    (P Q : Matrix H H ℂ) (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (Φ : List ℝ) : WellFormedAdjointCircuit (sourceCppAdjointWord P Q Φ) := by
  unfold sourceCppAdjointWord
  split
  · exact word_wellFormed P Q hP hQ _
  · exact (word_wellFormed Q P hQ hP _).swapQueries

/-- The original data port is merely lifted over spectator wires. -/
theorem data_oracle_unitary {L H : Type} [Fintype L] [DecidableEq L]
    [Fintype H] [DecidableEq H] (U : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) :
    cppDataOracle (J := L) U ∈ Matrix.unitaryGroup (L × (Bool × H)) ℂ :=
  parallelOracle_unitary (tensorGate_unitary (Submonoid.one_mem _) hU)

/-- The uniform square-root phases are interpreted as an actual counted
AdjointStep body against the original spectator-lifted source. The inverse
is its literal reversed program, not a free adjoint gate. -/
theorem uniform_sqrt_adjoint_body (J : ℕ) (hJ : 0 < J) :
    ∃ Φ : List ℝ, Φ.length = 2 * J ∧
      ∀ (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
        (A : Matrix I I ℂ) (U : Matrix H H ℂ) (F : Matrix H I ℂ),
        ProjectedUnitaryEncoding A U F F → ‖A‖ ≤ 5 / 8 →
        let body := sourceCppAdjointWord (rangeProjector F) (rangeProjector F) Φ
        let O := cppDataOracle (J := Bool) U
        WellFormedAdjointCircuit body ∧
          BlockEncoding (positiveComplementSqrt (Aᴴ * A)) (evaluate O body)
            (sourceAverageClean F) (sourceAverageClean F) 1 ((25 / 64 : ℝ) ^ (J + 1)) ∧
          adjointQueryCount body = 2 * J ∧ adjointGateCount body = 6 * J ∧
          evaluate O (adjointCircuit body) = (evaluate O body)ᴴ ∧
          adjointQueryCount (adjointCircuit body) = 2 * J ∧
          adjointGateCount (adjointCircuit body) = 6 * J := by
  obtain ⟨Φ, hlen, _, hblock⟩ :=
    Qatlib.ComplementSquareRootCandidate.uniform_complement_sqrt_consumer J hJ
  refine ⟨Φ, hlen, ?_⟩
  intro H I _ _ _ _ A U F henc hA
  dsimp only
  have hP := rangeProjector_isOrthogonalProjector henc.right_isometry
  have hw := source_word_wellFormed (rangeProjector F) (rangeProjector F) hP hP Φ
  have hb := hblock H I A U F henc hA
  rw [← source_word_evaluate] at hb
  have hc := source_word_counts (rangeProjector F) (rangeProjector F) Φ
  rw [hlen] at hc
  have hg : adjointGateCount (sourceCppAdjointWord (rangeProjector F) (rangeProjector F) Φ) =
      6 * J := by omega
  refine ⟨hw, hb, hc.1, hg, evaluate_adjointCircuit _ _, ?_, ?_⟩
  · simpa only [adjointQueryCount_adjointCircuit] using hc.1
  · simpa only [adjointGateCount_adjointCircuit] using hg

end Qatlib.CPPAdjointRealizationCandidate
