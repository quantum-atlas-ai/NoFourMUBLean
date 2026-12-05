import QatlibOpenQuestions.Concepts.ResolventCompiler.MixedFreshReceipt
import QatlibOpenQuestions.Concepts.ResolventCompiler.BoundedReceiptSum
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

/-! OQ local candidate. A finite number of instrument receipts with
bounded prices has finite charge support. This exact bound permits
charge erasure by a finite sum of CP maps, including zero-price paths. -/
set_option autoImplicit false
namespace Qatlib.MixedReceiptSupportCandidate
open Matrix

variable {C L O : Type} [Fintype L] [DecidableEq O] {D : ℕ}

theorem above_budget (I : C → Instrument L D D) (dest : C → L → O ⊕ C) (price : C → L → ℕ)
    (B : ℕ) (hB : ∀ c l, price c l ≤ B) (fuel : ℕ) (c : C) (o : O) (k : ℕ)
    (hk : fuel*B < k) : mixedHaltMap I dest price fuel c o k=0 := by
  induction fuel generalizing c k with
  | zero => rfl
  | succ fuel ih =>
    rw [mixedHaltMap]
    apply Finset.sum_eq_zero
    intro l _
    have hc := hB c l
    have hk' : fuel*B+B < k := by simpa only [Nat.succ_mul] using hk
    by_cases hfit : price c l ≤ k
    · rw [if_pos hfit]
      cases hd : dest c l with
      | inl out =>
        have hne : price c l ≠ k := by omega
        simp only [hne,and_false,if_false]
      | inr c' =>
        dsimp only
        rw [ih c' (k-price c l) (by omega),LinearMap.zero_comp]
    · rw [if_neg hfit]

#print axioms above_budget
end Qatlib.MixedReceiptSupportCandidate
