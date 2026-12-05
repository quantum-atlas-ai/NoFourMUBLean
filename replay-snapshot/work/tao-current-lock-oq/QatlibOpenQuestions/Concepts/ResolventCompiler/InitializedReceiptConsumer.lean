import QatlibOpenQuestions.Concepts.ResolventCompiler.MixedReceiptErasure
import QatlibOpenQuestions.Concepts.ResolventCompiler.InitializedRecordErasure
import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteInitializedLoop
import QatlibOpenQuestions.Concepts.ResolventCompiler.InstrumentSequentialRecords
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdaptiveQuery.RawProcess
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
open Qatlib.Concepts.FairRandomBits.GeometricRetry
open Qatlib.Concepts.InstrumentSeq.SeqAssoc
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.MixedInstrument.ClockBridge
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.StoppingCore.BranchCostCore
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

/-! OQ local candidate. The actual mixed receipt program, its total
cost law, and its retained first-success quantum output use the same
publicly initialized fine instrument. This consumer joins both exact
projections before claiming finite-retry cost or output guarantees. -/
set_option autoImplicit false
namespace Qatlib.InitializedReceiptConsumerCandidate
open Matrix Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw FreshReceiptProjectionCandidate MixedFreshReceiptCandidate
open scoped ComplexOrder ENNReal

variable {L : Type} [Fintype L] [DecidableEq L] {N D : ℕ}

noncomputable def singleLaw (I : Instrument L N D) (j : Fin N) (cost : L → ℕ) : CostedLaw L :=
  (instrumentPMF I (isDensityOperator_outerProduct (normalized_ket j))).map (fun l => (l,cost l))

noncomputable def receipts (I : Instrument L N D) (j : Fin N) (accept : L → Bool) (cost : L → ℕ)
    (fuel : ℕ) (ρ : ClockDensity D) : CostedLaw ((L × ClockDensity D) ⊕ (Unit × ClockDensity D)) :=
  branchCostRun (mixedNext (machine I j) (destination accept) (fun _ l => cost l)) fuel (.inr ((),ρ))

omit [DecidableEq L] in
theorem cost_identity (I : Instrument L N D) (j : Fin N) (accept : L → Bool) (cost : L → ℕ)
    (fuel : ℕ) (ρ : ClockDensity D) :
    expectedCost (receipts I j accept cost fuel ρ)=
      expectedCost (FiniteFreshRetryCandidate.run (singleLaw I j cost) accept fuel) := by
  have h := congrArg expectedCost (MixedFreshReceiptCandidate.projected_run I j accept cost fuel ρ)
  simpa only [receipts,singleLaw,resultMap,expectedCost,expectation_map] using! h

omit [DecidableEq L] in
theorem acceptance_mass (I : Instrument L N D) (j : Fin N) (accept : L → Bool) (cost : L → ℕ) :
    event (singleLaw I j cost) (fun z => accept z.1=true)=
      ENNReal.ofReal (instrumentProb (I.coarsen accept) (outerProduct (Ket j)) true) := by
  exact (InstrumentSequentialRecordsCandidate.charged_event
    (instrumentPMF I (isDensityOperator_outerProduct (normalized_ket j))) cost (fun l => accept l=true)).trans
      (InstrumentSequentialRecordsCandidate.event_coarsen I _ (isDensityOperator_outerProduct (normalized_ket j)) accept true)

omit [DecidableEq L] in
theorem cost_and_tail (I : Instrument L N D) (j : Fin N) (accept : L → Bool) (cost : L → ℕ)
    (fuel : ℕ) (ρ : ClockDensity D)
    (hp : (1/392 : ℝ) ≤ instrumentProb (I.coarsen accept) (outerProduct (Ket j)) true) :
    expectedCost (receipts I j accept cost fuel ρ) ≤ 392*expectedCost (singleLaw I j cost) ∧
      event (resultMap (receipts I j accept cost fuel ρ) (erase Prod.fst)) (fun z => z.1=none) ≤
        (391/392 : ℝ≥0∞)^fuel := by
  have he : ENNReal.ofReal (1/392 : ℝ)=(1/392 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hs : (1/392 : ℝ≥0∞) ≤ event (singleLaw I j cost) (fun z => accept z.1=true) := by
    rw [acceptance_mass,← he]
    exact ENNReal.ofReal_le_ofReal hp
  obtain ⟨hc,ht⟩ := FiniteFreshRetryCandidate.constant_cost_of_success (singleLaw I j cost) accept hs fuel
  refine ⟨?_,?_⟩
  · rw [cost_identity]
    exact hc
  · rw [receipts,MixedFreshReceiptCandidate.projected_run]
    exact ht

theorem accepted_map (I : Instrument L N D) (j : Fin N) (accept : L → Bool) (cost : L → ℕ)
    (B : ℕ) (hB : ∀ l, cost l ≤ B) (fuel : ℕ) :
    MixedReceiptErasureCandidate.eraseLabels (PubliclyInitializedInstrumentCandidate.instrument I j) accept cost B fuel=
      loopPartialMap (PubliclyInitializedInstrumentCandidate.instrument (I.coarsen accept) j) fuel := by
  rw [MixedReceiptErasureCandidate.erased_map _ accept cost B hB fuel,InitializedRecordErasureCandidate.coarsen]

theorem successful_output (I : Instrument L N D) (j : Fin N) (accept : L → Bool) (cost : L → ℕ)
    (B : ℕ) (hB : ∀ l, cost l ≤ B) (fuel : ℕ) (hf : 0 < fuel) (ρ : ClockDensity D)
    (hp : 0 < instrumentProb (I.coarsen accept) (outerProduct (Ket j)) true) :
    ∃ hs : 0 < instrumentProb
        (FiniteInitializedLoopCandidate.instrument (PubliclyInitializedInstrumentCandidate.instrument (I.coarsen accept) j) fuel) ρ.val true,
      MixedReceiptErasureCandidate.eraseLabels (PubliclyInitializedInstrumentCandidate.instrument I j) accept cost B fuel ρ.val=
        (FiniteInitializedLoopCandidate.instrument (PubliclyInitializedInstrumentCandidate.instrument (I.coarsen accept) j) fuel).branch true ρ.val ∧
      (FiniteInitializedLoopCandidate.instrument (PubliclyInitializedInstrumentCandidate.instrument (I.coarsen accept) j) fuel).conditionalState ρ.val true hs=
        (I.coarsen accept).conditionalState (outerProduct (Ket j)) true hp := by
  obtain ⟨hs,he⟩ := FiniteInitializedLoopCandidate.conditional (I.coarsen accept) j fuel hf ρ.val ρ.property hp
  refine ⟨hs,?_,he⟩
  rw [accepted_map I j accept cost B hB fuel,FiniteInitializedLoopCandidate.branch_true]

#print axioms cost_identity
#print axioms acceptance_mass
#print axioms cost_and_tail
#print axioms accepted_map
#print axioms successful_output
end Qatlib.InitializedReceiptConsumerCandidate
