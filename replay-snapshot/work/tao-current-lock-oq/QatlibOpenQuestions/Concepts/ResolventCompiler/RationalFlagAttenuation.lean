import QatlibOpenQuestions.Concepts.ResolventCompiler.PreparedWordWiring
import QatlibOpenQuestions.Concepts.ResolventCompiler.RationalAttenuation
import Qatlib.Foundations.InstrumentCore.Measurement.MeasurementLaws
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
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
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

/-! OQ local candidate. A paid rational (3/5,4/5) rotation on one fresh
flag scales the actual successful data by 3/5. Both original source
interfaces and all prior work are retained as spectators. -/
set_option autoImplicit false
namespace Qatlib.RationalFlagAttenuationCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate RationalAttenuationCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Kronecker

noncomputable def gate (H : Type) [Fintype H] [DecidableEq H] : Matrix (Bool × H) (Bool × H) ℂ :=
  prepareRegister (I := H) (rotation (3/5) (4/5))
noncomputable def program (body : List (PreparedStep H)) :=
  ([.gate (gate H)] : List (PreparedStep (Bool × H))) ++ PreparedWordWiringCandidate.word (parallelWiring Bool) body

omit [Fintype I] [DecidableEq I] in
theorem program_evaluate (U B : Matrix H H ℂ) (body : List (PreparedStep H)) :
    evaluatePrepared (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B) (program body)=
      rotation (3/5) (4/5) ⊗ₖ evaluatePrepared U B body := by
  rw [program,evaluatePrepared_append]
  erw [PreparedWordWiringCandidate.evaluate_word (parallelWiring Bool) U B body]
  simp only [evaluatePrepared,preparedInstruction,Matrix.mul_one]
  change (rotation (3/5) (4/5) ⊗ₖ (1 : Matrix H H ℂ))*parallelOracle (J := Bool) (evaluatePrepared U B body)=_
  rw [parallelOracle_eq_kronecker,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

omit [Fintype I] [DecidableEq I] in
theorem program_valid (body : List (PreparedStep H)) (h : PreparedCircuitValid body) :
    PreparedCircuitValid (program body) := by
  have hg : gate H ∈ Matrix.unitaryGroup (Bool × H) ℂ :=
    prepareRegister_unitary (rotation_unitary (3/5) (4/5) (by norm_num))
  have hw := PreparedWordWiringCandidate.word_valid (parallelWiring Bool) body h
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · have he : c=PreparedStep.gate (gate H) := List.mem_singleton.mp hc
    subst c
    exact hg
  · exact hw c hc

omit [Fintype I] [DecidableEq I] in
theorem program_counts (body : List (PreparedStep H)) :
    preparedDataQueries (program body)=preparedDataQueries body ∧
      preparedInputQueries (program body)=preparedInputQueries body ∧
      preparedFixedGates (program body)=preparedFixedGates body+1 := by
  have hw := PreparedWordWiringCandidate.word_counts (parallelWiring (H := H) Bool) body
  obtain ⟨hq,hb,hg⟩ := preparedCounts_append ([.gate (gate H)] : List (PreparedStep (Bool × H)))
    (PreparedWordWiringCandidate.word (parallelWiring Bool) body)
  simp only [program,hq,hb,hg,preparedDataQueries,preparedInputQueries,preparedFixedGates,hw.1,hw.2.1,hw.2.2]
  omega

omit [Fintype I] [DecidableEq I] in
theorem decoded_vector (F : Matrix H I ℂ) (U B : Matrix H H ℂ) (body : List (PreparedStep H)) (j : H) :
    (tagFrame false F)ᴴ *ᵥ ApplyGate
      (evaluatePrepared (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B) (program body)) (Ket (false,j))=
      (3/5 : ℂ) • (Fᴴ *ᵥ ApplyGate (evaluatePrepared U B body) (Ket j)) := by
  rw [program_evaluate]
  have hv (x : Bool × H) : ApplyGate (rotation (3/5) (4/5) ⊗ₖ evaluatePrepared U B body) (Ket (false,j)) x=
      rotation (3/5) (4/5) x.1 false*evaluatePrepared U B body x.2 j := by
    rw [ApplyGate,mulVec_ket_apply]
    rfl
  ext i
  simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply,tagFrame,Matrix.of_apply,hv]
  simp [RationalAttenuationCandidate.rotation,ApplyGate,mulVec_ket_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

omit [DecidableEq I] in
theorem decoded_mass (F : Matrix H I ℂ) (U B : Matrix H H ℂ) (body : List (PreparedStep H)) (j : H) :
    MeasureProb ((tagFrame false F)ᴴ *ᵥ ApplyGate
      (evaluatePrepared (parallelOracle (J := Bool) U) (parallelOracle (J := Bool) B) (program body)) (Ket (false,j))) Finset.univ=
      (9/25 : ℝ)*MeasureProb (Fᴴ *ᵥ ApplyGate (evaluatePrepared U B body) (Ket j)) Finset.univ := by
  rw [decoded_vector,measureProb_smul]
  norm_num

#print axioms program_evaluate
#print axioms program_valid
#print axioms program_counts
#print axioms decoded_vector
#print axioms decoded_mass
end Qatlib.RationalFlagAttenuationCandidate
