import QatlibOpenQuestions.Concepts.ResolventCompiler.MixedReceiptSupport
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

/-! OQ local candidate. Erasing all supported charge slices is an
operator identity, not merely equality of trace masses. The receipt
cutoff includes every finite path's actual cost. -/
set_option autoImplicit false
namespace Qatlib.MixedReceiptErasureCandidate
open Matrix MixedFreshReceiptCandidate

variable {L : Type} [Fintype L] [DecidableEq L] {D : ℕ}

private theorem linear_ite_apply (p : Prop) [Decidable p]
    (A B : Operator D →ₗ[ℂ] Operator D) (X : Operator D) :
    (if p then A else B) X=if p then A X else B X := by
  split_ifs <;> rfl

noncomputable def eraseCharge (I : Instrument L D D) (accept : L → Bool) (cost : L → ℕ)
    (B fuel : ℕ) (l : L) : Operator D →ₗ[ℂ] Operator D :=
  ∑ k ∈ Finset.range (fuel*B+1), mixedHaltMap (fun _ : Unit => I) (destination accept)
    (fun _ a => cost a) fuel () l k

theorem charge_step (I : Instrument L D D) (accept : L → Bool) (cost : L → ℕ)
    (B : ℕ) (hB : ∀ a, cost a ≤ B) (fuel : ℕ) (l : L) (X : Operator D) :
    eraseCharge I accept cost B (fuel+1) l X=
      ∑ a : L, if accept a then (if a=l then I.branch a X else 0)
        else eraseCharge I accept cost B fuel l (I.branch a X) := by
  classical
  simp only [eraseCharge,LinearMap.sum_apply,mixedHaltMap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : accept a=true
  · simp only [destination,if_pos ha,linear_ite_apply,LinearMap.zero_apply]
    have hmem : cost a ∈ Finset.range ((fuel+1)*B+1) := by
      simp only [Finset.mem_range,Nat.add_mul,Nat.one_mul]
      have h := hB a
      omega
    rw [Finset.sum_eq_single (cost a)]
    · simp
    · intro k _ hk
      have hne : cost a ≠ k := Ne.symm hk
      simp [hne]
    · exact fun h => False.elim (h hmem)
  · simp only [destination,if_neg ha,linear_ite_apply,LinearMap.zero_apply,LinearMap.comp_apply]
    change (∑ k ∈ Finset.range ((fuel+1)*B+1), if cost a ≤ k then
      mixedHaltMap (fun _ : Unit => I) (destination accept) (fun _ a => cost a) fuel () l (k-cost a) (I.branch a X) else 0)=_
    exact BoundedReceiptSumCandidate.shift_sum
      (fun k => mixedHaltMap (fun _ : Unit => I) (destination accept) (fun _ a => cost a) fuel () l k (I.branch a X))
      fuel B (cost a) (hB a) (fun k hk => by
      rw [MixedReceiptSupportCandidate.above_budget (fun _ : Unit => I) (destination accept)
        (fun _ a => cost a) B (fun _ a => hB a) fuel () l k hk]
      rfl)

noncomputable def eraseLabels (I : Instrument L D D) (accept : L → Bool) (cost : L → ℕ)
    (B fuel : ℕ) : Operator D →ₗ[ℂ] Operator D :=
  ∑ l : L, eraseCharge I accept cost B fuel l

omit [DecidableEq L] in
theorem selected_sum (I : Instrument L D D) (accept : L → Bool)
    (T : Operator D →ₗ[ℂ] Operator D) (X : Operator D) :
    (∑ a : L, if accept a then I.branch a X else T (I.branch a X))=
      (I.coarsen accept).branch true X+T ((I.coarsen accept).branch false X) := by
  classical
  simp only [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen,LinearMap.sum_apply,Finset.sum_filter,map_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : accept a=true
  · simp [ha]
  · have hf : accept a=false := Bool.eq_false_iff.mpr ha
    simp [hf]

theorem labels_step (I : Instrument L D D) (accept : L → Bool) (cost : L → ℕ)
    (B : ℕ) (hB : ∀ a, cost a ≤ B) (fuel : ℕ) (X : Operator D) :
    eraseLabels I accept cost B (fuel+1) X=
      (I.coarsen accept).branch true X+eraseLabels I accept cost B fuel ((I.coarsen accept).branch false X) := by
  rw [eraseLabels,LinearMap.sum_apply]
  simp_rw [charge_step I accept cost B hB fuel]
  rw [Finset.sum_comm]
  calc
    _=∑ a : L, if accept a then I.branch a X else eraseLabels I accept cost B fuel (I.branch a X) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : accept a=true
      · simp [ha]
      · simp only [if_neg ha,eraseLabels,LinearMap.sum_apply]
    _=_ := selected_sum I accept _ X

private theorem continue_first (I : Instrument Bool D D) (fuel : ℕ) (X : Operator D) :
    loopContinueMap I fuel (I.branch false X)=loopContinueMap I (fuel+1) X := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simp only [loopContinueMap_succ_apply,ih]

theorem loop_first_step (I : Instrument Bool D D) (fuel : ℕ) (X : Operator D) :
    loopPartialMap I (fuel+1) X=I.branch true X+loopPartialMap I fuel (I.branch false X) := by
  rw [loopPartialMap_apply,Finset.sum_range_succ',loopPartialMap_apply]
  simp only [loopHaltAt_apply,loopContinueMap_zero_apply,continue_first]
  exact add_comm _ _

theorem erased_map (I : Instrument L D D) (accept : L → Bool) (cost : L → ℕ)
    (B : ℕ) (hB : ∀ a, cost a ≤ B) (fuel : ℕ) :
    eraseLabels I accept cost B fuel=loopPartialMap (I.coarsen accept) fuel := by
  apply LinearMap.ext
  intro X
  induction fuel generalizing X with
  | zero => simp [eraseLabels,eraseCharge,mixedHaltMap,loopPartialMap]
  | succ fuel ih => rw [labels_step I accept cost B hB fuel,ih,loop_first_step]

noncomputable def rejectedMap (I : Instrument L D D) (accept : L → Bool) : ℕ → (Operator D →ₗ[ℂ] Operator D)
  | 0 => LinearMap.id
  | fuel+1 => ∑ a : L, if accept a then 0 else (rejectedMap I accept fuel).comp (I.branch a)

omit [DecidableEq L] in
theorem rejected_map (I : Instrument L D D) (accept : L → Bool) (fuel : ℕ) :
    rejectedMap I accept fuel=loopContinueMap (I.coarsen accept) fuel := by
  classical
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    apply LinearMap.ext
    intro X
    rw [rejectedMap,LinearMap.sum_apply]
    have he : (∑ a : L, (if accept a then 0 else (rejectedMap I accept fuel).comp (I.branch a)) X)=
        rejectedMap I accept fuel ((I.coarsen accept).branch false X) := by
      simp only [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.coarsen,LinearMap.sum_apply,Finset.sum_filter,map_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : accept a=true
      · simp [ha]
      · have hf : accept a=false := Bool.eq_false_iff.mpr ha
        simp [hf]
    rw [he,ih,continue_first]

#print axioms charge_step
#print axioms selected_sum
#print axioms labels_step
#print axioms loop_first_step
#print axioms erased_map
#print axioms rejected_map
end Qatlib.MixedReceiptErasureCandidate
