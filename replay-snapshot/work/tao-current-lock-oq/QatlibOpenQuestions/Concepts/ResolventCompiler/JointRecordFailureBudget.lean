module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. Combine a bad coarse-record budget with a
retry-refusal bound that is required only on good records. The joint
law is arbitrary; no record/outcome independence or posterior confidence
assumption is made. -/
set_option autoImplicit false
namespace Qatlib.JointRecordFailureBudgetCandidate

variable {R : Type} [Fintype R] [DecidableEq R]

theorem budget (q : R × Bool → ℝ) (hq : ∀ z, 0 ≤ q z) (hs : ∑ z, q z=1)
    (good : Finset R) (ζ δ : ℝ) (hδ : 0 ≤ δ)
    (hbad : (∑ r : R, if r ∈ good then 0 else q (r,true)+q (r,false)) ≤ ζ)
    (hfail : ∀ r ∈ good, q (r,false) ≤ δ*(q (r,true)+q (r,false))) :
    (∑ z : R × Bool, if z.1 ∈ good ∧ z.2=true then 0 else q z) ≤ ζ+δ := by
  have hrow (r : R) : (∑ b : Bool, if r ∈ good ∧ b=true then 0 else q (r,b)) ≤
      (if r ∈ good then 0 else q (r,true)+q (r,false))+δ*(q (r,true)+q (r,false)) := by
    by_cases hr : r ∈ good
    · simpa [hr] using hfail r hr
    · have hn := mul_nonneg hδ (add_nonneg (hq (r,true)) (hq (r,false)))
      simp only [hr,false_and,if_false,Fintype.sum_bool]
      linarith
  have h := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hrow r)
  have hsum : (∑ r : R, (q (r,true)+q (r,false)))=1 := by
    simpa only [Fintype.sum_prod_type,Fintype.sum_bool] using hs
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hsum,mul_one] at h
  rw [Fintype.sum_prod_type]
  linarith

#print axioms budget
end Qatlib.JointRecordFailureBudgetCandidate
