import QatlibOpenQuestions.Concepts.ResolventCompiler.InitializedReceiptConsumer
import QatlibOpenQuestions.Concepts.ResolventCompiler.ConstantSuccessFuel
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

/-! OQ local candidate. Every finite initialized retry has a paid
public cost cap, without any success lower bound. Separately, a genuine
single-attempt success bound controls the actual quantum refusal branch. -/
set_option autoImplicit false
namespace Qatlib.InitializedRetryPublicBoundCandidate
open Matrix Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open scoped ENNReal

theorem finite_cost {A : Type} (attempt : CostedLaw A) (accept : A → Bool) (fuel : ℕ) :
    expectedCost (FiniteFreshRetryCandidate.run attempt accept fuel) ≤ fuel*expectedCost attempt := by
  rw [FiniteFreshRetryCandidate.cost]
  have hs : (∑ i ∈ Finset.range fuel, (FiniteFreshRetryCandidate.failure attempt accept)^i) ≤ (fuel : ℝ≥0∞) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range fuel, (1 : ℝ≥0∞) := Finset.sum_le_sum (fun _i _ =>
        pow_le_one₀ zero_le (event_le_one attempt _))
      _ = _ := by simp
  exact (mul_le_mul_right hs _).trans_eq (mul_comm _ _)

variable {L : Type} [Fintype L] [DecidableEq L] {N D : ℕ}

omit [DecidableEq L] in
theorem single_cost (I : Instrument L N D) (j : Fin N) (cost : L → ℕ)
    (B : ℕ) (hB : ∀ l, cost l ≤ B) :
    expectedCost (InitializedReceiptConsumerCandidate.singleLaw I j cost) ≤ B := by
  rw [InitializedReceiptConsumerCandidate.singleLaw,expectedCost,expectation_map]
  calc
    _ ≤ expectation (instrumentPMF I (isDensityOperator_outerProduct (normalized_ket j))) (fun _ => (B : ℝ≥0∞)) := by
      apply ENNReal.tsum_le_tsum
      intro l
      exact mul_le_mul_right (Nat.cast_le.mpr (hB l)) _
    _ = _ := expectation_const _ _

omit [DecidableEq L] in
theorem receipt_cost (I : Instrument L N D) (j : Fin N) (accept : L → Bool) (cost : L → ℕ)
    (B : ℕ) (hB : ∀ l, cost l ≤ B) (fuel setup : ℕ) (ρ : ClockDensity D) :
    expectedCost (charge setup (InitializedReceiptConsumerCandidate.receipts I j accept cost fuel ρ)) ≤
      setup+(fuel : ℝ≥0∞)*B := by
  rw [expectedCost_charge,InitializedReceiptConsumerCandidate.cost_identity]
  apply add_le_add le_rfl
  exact (finite_cost _ accept fuel).trans (mul_le_mul_right (single_cost I j cost B hB) _)

theorem quantum_refusal (I : Instrument Bool N D) (j : Fin N) (r : ℕ) (ρ : ClockDensity D)
    (hs : (1/392 : ℝ) ≤ instrumentProb I (outerProduct (Ket j)) true) :
    instrumentProb (FiniteInitializedLoopCandidate.instrument
      (PubliclyInitializedInstrumentCandidate.instrument I j) (ConstantSuccessFuelCandidate.binaryFuel r)) ρ.val false ≤
      ((2 : ℝ)^r)⁻¹ := by
  rw [FiniteInitializedLoopCandidate.failure_probability _ _ _ _ ρ.property]
  have h := sum_instrumentProb_isDensityOperator I (isDensityOperator_outerProduct (normalized_ket j))
  rw [Fintype.sum_bool] at h
  have hq : instrumentProb I (outerProduct (Ket j)) false ≤ (391/392 : ℝ) := by linarith
  exact (pow_le_pow_left₀ (instrumentProb_nonneg I (outerProduct_posSemidef _) false) hq _).trans
    (ConstantSuccessFuelCandidate.binary_real_tail r)

#print axioms finite_cost
#print axioms single_cost
#print axioms receipt_cost
#print axioms quantum_refusal
end Qatlib.InitializedRetryPublicBoundCandidate
