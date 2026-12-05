import QatlibOpenQuestions.Concepts.ResolventCompiler.InitializedReceiptConsumer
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

/-! OQ local candidate. Exhaustion of the actual paid finite retry
has exactly the false-branch probability of its quantum instrument.
The equality holds for arbitrary label-dependent prices and setup. -/
set_option autoImplicit false
namespace Qatlib.RetryFailureReceiptCandidate
open Matrix Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw FreshReceiptProjectionCandidate
open scoped ENNReal

variable {L : Type} [Fintype L] [DecidableEq L] {N D : ℕ}

def halted {A B : Type} : A ⊕ B → Bool
  | .inl _ => true
  | .inr _ => false

theorem result_cost {A B : Type} (law : CostedLaw A) (f : A → B) :
    expectedCost (resultMap law f)=expectedCost law := by
  simp only [resultMap,expectedCost,expectation_map]

omit [DecidableEq L] in
theorem failure_event (I : Instrument L N D) (j : Fin N) (accept : L → Bool) (cost : L → ℕ)
    (fuel setup : ℕ) (ρ : ClockDensity D) :
    event (resultMap (charge setup (InitializedReceiptConsumerCandidate.receipts I j accept cost fuel ρ))
      (erase Prod.fst)) (fun z => z.1=none)=
        ENNReal.ofReal (instrumentProb (FiniteInitializedLoopCandidate.instrument
          (PubliclyInitializedInstrumentCandidate.instrument (I.coarsen accept) j) fuel) ρ.val false) := by
  rw [map_charge,event_charge_general,InitializedReceiptConsumerCandidate.receipts,
    MixedFreshReceiptCandidate.projected_run,FiniteFreshRetryCandidate.exhaustion,
    FiniteInitializedLoopCandidate.failure_probability _ _ _ _ ρ.property]
  have hf : FiniteFreshRetryCandidate.failure (InitializedReceiptConsumerCandidate.singleLaw I j cost) accept=
      ENNReal.ofReal (instrumentProb (I.coarsen accept) (outerProduct (Ket j)) false) := by
    exact (InstrumentSequentialRecordsCandidate.charged_event
      (instrumentPMF I (isDensityOperator_outerProduct (normalized_ket j))) cost
      (fun l => accept l=false)).trans
        (InstrumentSequentialRecordsCandidate.event_coarsen I _
          (isDensityOperator_outerProduct (normalized_ket j)) accept false)
  change (FiniteFreshRetryCandidate.failure (InitializedReceiptConsumerCandidate.singleLaw I j cost) accept)^fuel=_
  rw [hf,ENNReal.ofReal_pow (instrumentProb_nonneg (I.coarsen accept) (outerProduct_posSemidef _) false)]

omit [DecidableEq L] in
theorem flag_failure (I : Instrument L N D) (j : Fin N) (accept : L → Bool) (cost : L → ℕ)
    (fuel setup : ℕ) (ρ : ClockDensity D) :
    event (resultMap (charge setup (InitializedReceiptConsumerCandidate.receipts I j accept cost fuel ρ))
      halted) (fun z => z.1=false)=
        ENNReal.ofReal (instrumentProb (FiniteInitializedLoopCandidate.instrument
          (PubliclyInitializedInstrumentCandidate.instrument (I.coarsen accept) j) fuel) ρ.val false) := by
  calc
    _ = event (resultMap (charge setup (InitializedReceiptConsumerCandidate.receipts I j accept cost fuel ρ))
        (erase Prod.fst)) (fun z => z.1=none) := by
      simp only [resultMap,event_map]
      apply event_congr
      intro z
      cases z.1 <;> simp [halted,erase]
    _ = _ := failure_event I j accept cost fuel setup ρ

#print axioms failure_event
#print axioms result_cost
#print axioms flag_failure
end Qatlib.RetryFailureReceiptCandidate
