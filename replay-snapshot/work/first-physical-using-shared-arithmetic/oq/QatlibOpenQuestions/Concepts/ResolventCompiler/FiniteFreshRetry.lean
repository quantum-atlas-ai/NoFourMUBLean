module

public import Qatlib.Concepts.AEMeanReadout.LocalAEBackend.FiniteStoppingTail
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.LinearLearning.ConcisePipeline

/-! OQ local candidate. Finite independent fresh-attempt retries retain
the joint outcome/cost law within every attempt. Exhaustion is an
explicit result. No independence of an attempt's cost and acceptance
is required; the fresh continuation always uses the same full law. -/
set_option autoImplicit false
namespace Qatlib.FiniteFreshRetryCandidate
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open scoped ENNReal Classical

variable {A : Type}

noncomputable def run (attempt : CostedLaw A) (accept : A → Bool) : ℕ → CostedLaw (Option A)
  | 0 => ret none
  | fuel+1 => bind attempt (fun a => if accept a then ret (some a) else run attempt accept fuel)

noncomputable def failure (attempt : CostedLaw A) (accept : A → Bool) : ℝ≥0∞ :=
  event attempt (fun x => accept x.1=false)

theorem weighted_failure (attempt : CostedLaw A) (accept : A → Bool) (c : ℝ≥0∞) :
    expectation attempt (fun x => if accept x.1 then 0 else c)=failure attempt accept*c := by
  simp only [expectation,failure,event,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro x
  by_cases h : accept x.1=true
  · simp [h]
  · have hf : accept x.1=false := Bool.eq_false_iff.mpr h
    simp [hf]

theorem cost_step (attempt : CostedLaw A) (accept : A → Bool) (fuel : ℕ) :
    expectedCost (run attempt accept (fuel+1))=expectedCost attempt+
      failure attempt accept*expectedCost (run attempt accept fuel) := by
  rw [run,expectedCost_bind]
  congr 1
  rw [← weighted_failure]
  apply expectation_congr
  intro x
  by_cases h : accept x.1=true <;> simp [h]

theorem exhaustion_step (attempt : CostedLaw A) (accept : A → Bool) (fuel : ℕ) :
    event (run attempt accept (fuel+1)) (fun x => x.1=none)=
      failure attempt accept*event (run attempt accept fuel) (fun x => x.1=none) := by
  rw [run,Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind,event_bind_general,← weighted_failure]
  apply expectation_congr
  intro x
  rw [event_charge_general]
  by_cases h : accept x.1=true <;> simp [h,event_ret]

theorem exhaustion (attempt : CostedLaw A) (accept : A → Bool) (fuel : ℕ) :
    event (run attempt accept fuel) (fun x => x.1=none)=(failure attempt accept)^fuel := by
  induction fuel with
  | zero => simp [run,event_ret]
  | succ fuel ih => rw [exhaustion_step,ih,pow_succ']

theorem cost (attempt : CostedLaw A) (accept : A → Bool) (fuel : ℕ) :
    expectedCost (run attempt accept fuel)=expectedCost attempt*∑ i ∈ Finset.range fuel, (failure attempt accept)^i := by
  induction fuel with
  | zero => simp [run]
  | succ fuel ih =>
    rw [cost_step,ih,Finset.sum_range_succ']
    simp only [pow_zero,pow_succ',← Finset.mul_sum]
    ring

theorem cost_geometric (attempt : CostedLaw A) (accept : A → Bool) (fuel : ℕ) :
    expectedCost (run attempt accept fuel) ≤ expectedCost attempt*(1-failure attempt accept)⁻¹ := by
  rw [cost,← ENNReal.tsum_geometric]
  apply mul_le_mul_right
  exact ENNReal.sum_le_tsum _

theorem exhaustion_bound (attempt : CostedLaw A) (accept : A → Bool) (q : ℝ≥0∞)
    (hq : failure attempt accept ≤ q) (fuel : ℕ) :
    event (run attempt accept fuel) (fun x => x.1=none) ≤ q^fuel := by
  rw [exhaustion]
  exact pow_le_pow_left' hq fuel

theorem mass_partition (attempt : CostedLaw A) (accept : A → Bool) :
    event attempt (fun x => accept x.1=true)+failure attempt accept=1 := by
  rw [failure,event,event,← expectation_add]
  calc
    _=expectation attempt (fun _ => 1) := by
      apply expectation_congr
      intro x
      by_cases h : accept x.1=true
      · simp [h]
      · have hf : accept x.1=false := Bool.eq_false_iff.mpr h
        simp [hf]
    _=1 := expectation_const attempt 1

theorem cost_bound (attempt : CostedLaw A) (accept : A → Bool) (q : ℝ≥0∞)
    (hq : failure attempt accept ≤ q) (fuel : ℕ) :
    expectedCost (run attempt accept fuel) ≤ expectedCost attempt*(1-q)⁻¹ := by
  apply (cost_geometric attempt accept fuel).trans
  apply mul_le_mul_right
  exact ENNReal.inv_le_inv.mpr (tsub_le_tsub_left hq 1)

theorem constant_cost (attempt : CostedLaw A) (accept : A → Bool)
    (hq : failure attempt accept ≤ (391/392 : ℝ≥0∞)) (fuel : ℕ) :
    expectedCost (run attempt accept fuel) ≤ 392*expectedCost attempt := by
  have h := cost_bound attempt accept (391/392) hq fuel
  have he : (1-(391/392 : ℝ≥0∞))⁻¹=392 := by
    calc
      _=(ENNReal.ofReal (1-(391/392 : ℝ)))⁻¹ := by
        rw [ENNReal.ofReal_sub _ (by norm_num),ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      _=ENNReal.ofReal ((1-(391/392 : ℝ))⁻¹) := (ENNReal.ofReal_inv_of_pos (by norm_num)).symm
      _=392 := by norm_num
  rw [he] at h
  simpa only [mul_comm] using h

theorem failure_of_success (attempt : CostedLaw A) (accept : A → Bool)
    (hp : (1/392 : ℝ≥0∞) ≤ event attempt (fun x => accept x.1=true)) :
    failure attempt accept ≤ (391/392 : ℝ≥0∞) := by
  have hptop : event attempt (fun x => accept x.1=true) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (event_le_one _ _)
  have he : failure attempt accept=1-event attempt (fun x => accept x.1=true) :=
    ENNReal.eq_sub_of_add_eq hptop (by simpa only [add_comm] using mass_partition attempt accept)
  rw [he]
  apply (tsub_le_tsub_left hp 1).trans_eq
  calc
    (1 : ℝ≥0∞)-1/392=ENNReal.ofReal (1-(1/392 : ℝ)) := by
      rw [ENNReal.ofReal_sub _ (by norm_num),ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    _=391/392 := by
      norm_num only [show (1-(1/392 : ℝ))=391/392 by norm_num]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num

theorem constant_cost_of_success (attempt : CostedLaw A) (accept : A → Bool)
    (hp : (1/392 : ℝ≥0∞) ≤ event attempt (fun x => accept x.1=true)) (fuel : ℕ) :
    expectedCost (run attempt accept fuel) ≤ 392*expectedCost attempt ∧
      event (run attempt accept fuel) (fun x => x.1=none) ≤ (391/392 : ℝ≥0∞)^fuel :=
  ⟨constant_cost attempt accept (failure_of_success attempt accept hp) fuel,
    exhaustion_bound attempt accept _ (failure_of_success attempt accept hp) fuel⟩

#print axioms cost_step
#print axioms exhaustion_step
#print axioms exhaustion
#print axioms cost
#print axioms cost_geometric
#print axioms exhaustion_bound
#print axioms mass_partition
#print axioms cost_bound
#print axioms constant_cost
#print axioms failure_of_success
#print axioms constant_cost_of_success
end Qatlib.FiniteFreshRetryCandidate
