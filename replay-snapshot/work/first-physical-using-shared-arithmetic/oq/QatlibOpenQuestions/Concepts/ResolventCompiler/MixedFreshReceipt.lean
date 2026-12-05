module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.FreshReceiptProjection
public import QatlibOpenQuestions.Concepts.ResolventCompiler.PubliclyInitializedInstrument
public import Qatlib.Concepts.MixedInstrument.ClockBridge.MixedInstrumentClock

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdaptiveQuery.RawProcess
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.FairRandomBits.GeometricRetry
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.MixedInstrument.ClockBridge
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

/-! OQ local candidate. The actual mixed-state receipt execution of
reset-before-attempt instruments has exactly the fresh-retry joint
result/cost law. The pinned finite CP receipt map retains every result
and accumulated charge, including zero-price transitions. -/
set_option autoImplicit false
namespace Qatlib.MixedFreshReceiptCandidate
open Matrix Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw FreshReceiptProjectionCandidate
open scoped ComplexOrder

variable {L : Type} [Fintype L] {N D : ℕ}

noncomputable def machine (I : Instrument L N D) (j : Fin N) : Unit → Instrument L D D :=
  fun _ => PubliclyInitializedInstrumentCandidate.instrument I j

def destination (accept : L → Bool) : Unit → L → L ⊕ Unit :=
  fun _ l => if accept l then .inl l else .inr ()

theorem next_eq (I : Instrument L N D) (j : Fin N) (accept : L → Bool) (cost : L → ℕ) :
    mixedNext (machine I j) (destination accept) (fun _ l => cost l)=
      next (instrumentPMF I (isDensityOperator_outerProduct (normalized_ket j))) accept cost
        (fun s l => (l,clockConditional (PubliclyInitializedInstrumentCandidate.instrument I j) s.2 l))
        (fun s l => ((),clockConditional (PubliclyInitializedInstrumentCandidate.instrument I j) s.2 l)) := by
  funext s
  simp only [mixedNext,mixedReceipt,machine,PMF.map_comp,Function.comp_def,
    PubliclyInitializedInstrumentCandidate.pmf,next]
  congr 1
  funext l
  by_cases h : accept l=true <;> simp [destination,h]

theorem projected_run (I : Instrument L N D) (j : Fin N) (accept : L → Bool) (cost : L → ℕ)
    (fuel : ℕ) (ρ : ClockDensity D) :
    resultMap (branchCostRun (mixedNext (machine I j) (destination accept) (fun _ l => cost l))
      fuel (.inr ((),ρ))) (erase Prod.fst)=
      FiniteFreshRetryCandidate.run
        ((instrumentPMF I (isDensityOperator_outerProduct (normalized_ket j))).map (fun l => (l,cost l))) accept fuel := by
  rw [next_eq]
  exact FreshReceiptProjectionCandidate.projected_run _ accept cost _ _ Prod.fst (fun _ _ => rfl) fuel ((),ρ)

theorem finite_receipt [DecidableEq L] (I : Instrument L N D) (j : Fin N) (accept : L → Bool) (cost : L → ℕ)
    (fuel k : ℕ) (l : L) (ρ : ClockDensity D) :
    CompletelyPositive (mixedHaltMap (machine I j) (destination accept) (fun _ l => cost l) fuel () l k) ∧
      TraceNonIncreasing (mixedHaltMap (machine I j) (destination accept) (fun _ l => cost l) fuel () l k) ∧
      ENNReal.ofReal ((Matrix.trace (mixedHaltMap (machine I j) (destination accept) (fun _ l => cost l) fuel () l k ρ.val)).re)=
        event (FiniteFreshRetryCandidate.run
          ((instrumentPMF I (isDensityOperator_outerProduct (normalized_ket j))).map (fun l => (l,cost l))) accept fuel)
          (fun z => z.2=k ∧ z.1=some l) := by
  obtain ⟨hc,ht,he⟩ := mixed_instrument_finite_halt_cp_bridge Unit L L D (machine I j)
    (destination accept) (fun _ l => cost l) fuel k () l ρ
  refine ⟨hc,ht,he.trans ?_⟩
  rw [← projected_run I j accept cost fuel ρ,resultMap,event_map]
  apply event_congr
  intro z
  cases hz : z.1 with
  | inl o => simp [erase,Prod.ext_iff]
  | inr s => simp [erase]

#print axioms next_eq
#print axioms projected_run
#print axioms finite_receipt
end Qatlib.MixedFreshReceiptCandidate
