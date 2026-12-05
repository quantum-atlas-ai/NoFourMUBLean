module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.SampledPreparedInstrument
public import Qatlib.Concepts.DimConditioning.EventCondition.RecordMixtures.RecordForgottenInstrument

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChoiKraus.ChoiKrausChar
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QuditTeleport.TeleportCore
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

/-! OQ local candidate. The success probability after forgetting only
the actual fair-bit record is the finite average of the real binary
branch masses. A common positive-record conditional density is preserved
by weighted record forgetting, including zero-probability records. -/
set_option autoImplicit false
namespace Qatlib.SampledWindowInstrumentCandidate
open Matrix Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.TrotterFormula.SuzukiFourth

variable {D : ℕ}

noncomputable def instrument (s : ℕ) (U B : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) (words : Fin (2^s) → List (PreparedStep (Fin D)))
    (hw : ∀ k, PreparedCircuitValid (words k)) (P : Operator D) (hP : IsOrthogonalProjector P) :
    Instrument Bool D D :=
  Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.forgetRecord (SampledPreparedInstrumentCandidate.instrument s U B hU hB words hw P hP)

theorem probability (s : ℕ) (U B : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) (words : Fin (2^s) → List (PreparedStep (Fin D)))
    (hw : ∀ k, PreparedCircuitValid (words k)) (P : Operator D) (hP : IsOrthogonalProjector P)
    (ψ : QState (Fin D)) (b : Bool) :
    instrumentProb (instrument s U B hU hB words hw P hP) (outerProduct ψ) b=
      (∑ k : Fin (2^s), ProjectiveBranchMass P b (ApplyGate (evaluatePrepared U B (words k)) ψ))/(2 : ℝ)^s := by
  rw [instrument,Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.probability]
  simp_rw [SampledPreparedInstrumentCandidate.record_probability]
  change (∑ ω : Reg s, ((2 : ℝ)^s)⁻¹ *
    ProjectiveBranchMass P b (ApplyGate (evaluatePrepared U B (words (bitVecEquiv s ω))) ψ))=_
  rw [← Finset.mul_sum]
  rw [Equiv.sum_comp (bitVecEquiv s) (fun k => ProjectiveBranchMass P b (ApplyGate (evaluatePrepared U B (words k)) ψ))]
  ring

theorem success_of_average (s : ℕ) (U B : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) (words : Fin (2^s) → List (PreparedStep (Fin D)))
    (hw : ∀ k, PreparedCircuitValid (words k)) (P : Operator D) (hP : IsOrthogonalProjector P)
    (ψ : QState (Fin D))
    (ha : (1/4 : ℝ) ≤ (∑ k : Fin (2^s), ProjectiveBranchMass P true
      (ApplyGate (evaluatePrepared U B (words k)) ψ))/(2 : ℝ)^s) :
    (1/4 : ℝ) ≤ instrumentProb (instrument s U B hU hB words hw P hP) (outerProduct ψ) true := by
  rwa [probability]

open scoped ComplexOrder in
theorem constant_output (s : ℕ) (U B : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) (words : Fin (2^s) → List (PreparedStep (Fin D)))
    (hw : ∀ k, PreparedCircuitValid (words k)) (P : Operator D) (hP : IsOrthogonalProjector P)
    (ρ σ : Operator D) (hρ : ρ.PosSemidef)
    (hσ : ∀ ω : Reg s, ∀ h : 0 < instrumentProb
        (SampledPreparedInstrumentCandidate.instrument s U B hU hB words hw P hP) ρ (ω,true),
      (SampledPreparedInstrumentCandidate.instrument s U B hU hB words hw P hP).conditionalState ρ (ω,true) h=σ)
    (hs : 0 < instrumentProb (instrument s U B hU hB words hw P hP) ρ true) :
    (instrument s U B hU hB words hw P hP).conditionalState ρ true hs=σ :=
  Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.constant_conditional _ ρ hρ σ hσ hs

#print axioms probability
#print axioms success_of_average
#print axioms constant_output
end Qatlib.SampledWindowInstrumentCandidate
