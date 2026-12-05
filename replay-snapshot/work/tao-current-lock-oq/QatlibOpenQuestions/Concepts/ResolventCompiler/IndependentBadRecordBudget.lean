module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.HeterogeneousBlockMedian

@[expose] public section

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-! OQ local candidate. A finite subset union bound for the product
record law. Subsets are proof objects, not an enumeration performed by
the estimator. Only a per-record bad-event bound is assumed. -/
set_option autoImplicit false
namespace Qatlib.IndependentBadRecordBudgetCandidate
open scoped Classical

variable {X : Type} [Fintype X] [_decidableX : DecidableEq X]

theorem subset_mass (p : FinDist X) (bad : X → Prop) [DecidablePred bad]
    (n : ℕ) (S : Finset (Fin n)) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin n → X => ∀ i ∈ S, bad (ω i)), p.probOf ω)=
      (∑ x ∈ Finset.univ.filter bad, p.prob x)^S.card := by
  let g : Fin n → X → ℝ := fun i x => if i ∈ S then if bad x then 1 else 0 else 1
  have hind (ω : Fin n → X) : (∏ i, g i (ω i))=if ∀ i ∈ S, bad (ω i) then 1 else 0 := by
    by_cases h : ∀ i ∈ S, bad (ω i)
    · rw [if_pos h]
      apply Finset.prod_eq_one
      intro i _
      by_cases hi : i ∈ S <;> simp [g,hi,h i]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i,hi,hb⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [g,hi,hb]
  have hfactor (i : Fin n) : (∑ x, p.prob x*g i x)=
      if i ∈ S then (∑ x ∈ Finset.univ.filter bad, p.prob x) else 1 := by
    by_cases hi : i ∈ S
    · simp [g,hi,Finset.sum_filter]
    · simp [g,hi,p.sum_one]
  have he := p.expect_prod g
  simp_rw [hind,hfactor] at he
  have hl : (∑ ω : Fin n → X, p.probOf ω*(if ∀ i ∈ S, bad (ω i) then 1 else 0))=
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → X => ∀ i ∈ S, bad (ω i)), p.probOf ω := by
    simp [Finset.sum_filter]
  rw [hl] at he
  simpa using he

theorem many_bad (p : FinDist X) (bad : X → Prop) [DecidablePred bad]
    (n k : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hb : (∑ x ∈ Finset.univ.filter bad, p.prob x) ≤ q) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin n → X =>
      k ≤ (Finset.univ.filter (fun i => bad (ω i))).card), p.probOf ω) ≤ (2 : ℝ)^n*q^k := by
  have hnn (ω : Fin n → X) : 0 ≤ p.probOf ω := Finset.prod_nonneg (fun i _ => p.nonneg (ω i))
  let A : Finset (Fin n) → (Fin n → X) → Prop := fun S ω => k ≤ S.card ∧ ∀ i ∈ S, bad (ω i)
  have hsub : (Finset.univ.filter (fun ω : Fin n → X => k ≤ (Finset.univ.filter (fun i => bad (ω i))).card)) ⊆
      Finset.univ.filter (fun ω => ∃ S : Finset (Fin n), A S ω) := by
    intro ω hω
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact ⟨_,(Finset.mem_filter.mp hω).2,fun i hi => (Finset.mem_filter.mp hi).2⟩
  have hper (S : Finset (Fin n)) : (∑ ω ∈ Finset.univ.filter (A S), p.probOf ω) ≤ q^k := by
    by_cases hk : k ≤ S.card
    · have he : Finset.univ.filter (A S)=Finset.univ.filter (fun ω : Fin n → X => ∀ i ∈ S, bad (ω i)) := by
        ext ω
        simp [A,hk]
      rw [he,subset_mass]
      exact (pow_le_pow_left₀ (Finset.sum_nonneg (fun x _ => p.nonneg x)) hb _).trans
        (pow_le_pow_of_le_one hq0 hq1 hk)
    · simp [A,hk,pow_nonneg hq0]
  have hu := fintype_union_bound_mass p.probOf hnn A
  calc
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ∃ S : Finset (Fin n), A S ω), p.probOf ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hnn ω)
    _ ≤ ∑ S : Finset (Fin n), ∑ ω ∈ Finset.univ.filter (A S), p.probOf ω := hu
    _ ≤ ∑ _S : Finset (Fin n), q^k := Finset.sum_le_sum (fun S _ => hper S)
    _ = _ := by simp [Fintype.card_finset]

#print axioms subset_mass
#print axioms many_bad
end Qatlib.IndependentBadRecordBudgetCandidate
