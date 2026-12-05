module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.SampledBinaryRecords
public import QatlibOpenQuestions.Concepts.ResolventCompiler.BinaryProjectiveInstrument
public import Qatlib.Concepts.ReferenceError.RefTraceError.ChannelMixtureComposition

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChoiKraus.ChoiKrausChar
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. The joint quantum instrument is the semantics
of the actual fair-bit-selected prepared word followed by one binary
measurement. Its evaluated word family is not a free oracle-dependent
gate; the execution record law is proved pointwise equal to its Born law. -/
set_option autoImplicit false
namespace Qatlib.SampledPreparedInstrumentCandidate
open Matrix Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped ENNReal

noncomputable def recordDist (s : ℕ) : FinDist (Reg s) where
  prob _ := ((2 : ℝ)^s)⁻¹
  nonneg _ := by positivity
  sum_one := by simp

theorem record_weight (s : ℕ) (ω : Reg s) :
    ENNReal.ofReal ((recordDist s).prob ω)=PMF.uniformOfFintype' (Reg s) ω := by
  simp [recordDist,PMF.uniformOfFintype'_apply]

variable {D : ℕ}

noncomputable def instrument (s : ℕ) (U B : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) (words : Fin (2^s) → List (PreparedStep (Fin D)))
    (hw : ∀ k, PreparedCircuitValid (words k)) (P : Operator D) (hP : IsOrthogonalProjector P) :
    Instrument (Reg s × Bool) D D :=
  (unitaryMixtureInstrument (recordDist s) (fun ω => evaluatePrepared U B (words (bitVecEquiv s ω)))
    (fun ω => (hw (bitVecEquiv s ω)).evaluate_unitary hU hB)).seq (BinaryProjectiveInstrumentCandidate.instrument P hP)

theorem pure_branch (s : ℕ) (U B : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) (words : Fin (2^s) → List (PreparedStep (Fin D)))
    (hw : ∀ k, PreparedCircuitValid (words k)) (P : Operator D) (hP : IsOrthogonalProjector P)
    (ψ : QState (Fin D)) (ω : Reg s) (b : Bool) :
    (instrument s U B hU hB words hw P hP).branch (ω,b) (outerProduct ψ)=
      (((recordDist s).prob ω : ℝ) : ℂ) • outerProduct
        (ProjectiveBranch P b (ApplyGate (evaluatePrepared U B (words (bitVecEquiv s ω))) ψ)) := by
  have hm := (unitaryMixtureInstrument_spec (recordDist s)
    (fun ω => evaluatePrepared U B (words (bitVecEquiv s ω)))
    (fun ω => (hw _).evaluate_unitary hU hB) (outerProduct ψ) ω).1
  change (BinaryProjectiveInstrumentCandidate.instrument P hP).branch b
    ((unitaryMixtureInstrument (recordDist s) (fun ω => evaluatePrepared U B (words (bitVecEquiv s ω)))
      (fun ω => (hw _).evaluate_unitary hU hB)).branch ω (outerProduct ψ))=_
  have hsandwich (M : Operator D) :
      M*outerProduct ψ*Mᴴ=outerProduct (M *ᵥ ψ) :=
    Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch_outerProduct M ψ
  rw [hm,map_smul,hsandwich,BinaryProjectiveInstrumentCandidate.pure_branch]
  rfl

theorem record_probability (s : ℕ) (U B : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) (words : Fin (2^s) → List (PreparedStep (Fin D)))
    (hw : ∀ k, PreparedCircuitValid (words k)) (P : Operator D) (hP : IsOrthogonalProjector P)
    (ψ : QState (Fin D)) (ω : Reg s) (b : Bool) :
    instrumentProb (instrument s U B hU hB words hw P hP) (outerProduct ψ) (ω,b)=
      (recordDist s).prob ω*ProjectiveBranchMass P b (ApplyGate (evaluatePrepared U B (words (bitVecEquiv s ω))) ψ) := by
  rw [instrumentProb,pure_branch,Matrix.trace_smul,trace_outerProduct]
  simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    ProjectiveBranchMass,MeasureProb,BornProb]

theorem actual_records_agree (s : ℕ) (U B : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) (words : Fin (2^s) → List (PreparedStep (Fin D)))
    (hw : ∀ k, PreparedCircuitValid (words k)) (P : Operator D) (hP : IsOrthogonalProjector P)
    (j : Fin D) (ω : Reg s) (b : Bool) (n : ℕ) :
    SampledBinaryRecordsCandidate.run s U B hU hB words hw P hP j (ω,b,n)=
      if n=s then ENNReal.ofReal (instrumentProb (instrument s U B hU hB words hw P hP) (outerProduct (Ket j)) (ω,b)) else 0 := by
  rw [SampledBinaryRecordsCandidate.record_law,record_probability]
  by_cases hn : n=s
  · rw [if_pos hn,if_pos hn,ENNReal.ofReal_mul ((recordDist s).nonneg ω),record_weight]
  · rw [if_neg hn,if_neg hn]

#print axioms record_weight
#print axioms pure_branch
#print axioms record_probability
#print axioms actual_records_agree
end Qatlib.SampledPreparedInstrumentCandidate
