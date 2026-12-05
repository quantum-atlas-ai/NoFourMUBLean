module

public import Qatlib.Concepts.LinearLearning.ConcisePipeline.RandomizedCost
public import Mathlib.Tactic.IrreducibleDef

@[expose] public section

open Qatlib.Concepts.LinearLearning.ConcisePipeline

/-! OQ local candidate. The original front-end result/price law pays
its full realized cost before a record-selected continuation. Bad-row
cost is controlled by a uniform cap, without a record/cost independence
assumption or conditioning on acceptance. -/
set_option autoImplicit false
namespace Qatlib.RecordAdaptiveCostCandidate
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open scoped ENNReal Classical

theorem expected_bound {R B : Type} (front : CostedLaw R) (next : R → CostedLaw B)
    (good : R → Prop) (goodCap : R → ℝ≥0∞) (frontCap badCap ζ : ℝ≥0∞)
    (hfront : expectedCost front ≤ frontCap)
    (hgood : ∀ r, good r → expectedCost (next r) ≤ goodCap r)
    (hbad : ∀ r, ¬good r → expectedCost (next r) ≤ badCap)
    (hmass : event front (fun z => ¬good z.1) ≤ ζ) :
    expectedCost (bind front next) ≤
      frontCap+expectation front (fun z => if good z.1 then goodCap z.1 else 0)+ζ*badCap := by
  have hp : ∀ z : R × ℕ, expectedCost (next z.1) ≤
      (if good z.1 then goodCap z.1 else 0)+(if ¬good z.1 then badCap else 0) := by
    intro z
    by_cases h : good z.1
    · simpa [h] using hgood z.1 h
    · simpa [h] using hbad z.1 h
  have he : expectation front (fun z => expectedCost (next z.1)) ≤
      expectation front (fun z => if good z.1 then goodCap z.1 else 0)+
        expectation front (fun z => if ¬good z.1 then badCap else 0) := by
    rw [← expectation_add]
    exact ENNReal.tsum_le_tsum (fun z => mul_le_mul_right (hp z) (front z))
  have hb : expectation front (fun z => if ¬good z.1 then badCap else 0)=
      event front (fun z => ¬good z.1)*badCap := by
    simp only [expectation,event,← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro z
    by_cases h : good z.1 <;> simp [h]
  rw [hb] at he
  rw [expectedCost_bind]
  calc
    _ ≤ frontCap+(expectation front (fun z => if good z.1 then goodCap z.1 else 0)+
        event front (fun z => ¬good z.1)*badCap) := add_le_add hfront he
    _ ≤ frontCap+(expectation front (fun z => if good z.1 then goodCap z.1 else 0)+ζ*badCap) := by
      gcongr
    _ = _ := by rw [add_assoc]

#print axioms expected_bound
end Qatlib.RecordAdaptiveCostCandidate
