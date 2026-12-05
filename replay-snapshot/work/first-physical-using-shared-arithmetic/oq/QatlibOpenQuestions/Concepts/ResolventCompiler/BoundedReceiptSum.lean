module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-! OQ local candidate. Sum a shifted natural-number receipt slice
without dropping any supported charge. A finite support bound supplies
the exact cutoff; zero charges are included. -/
set_option autoImplicit false
namespace Qatlib.BoundedReceiptSumCandidate

theorem shift_sum {A : Type} [AddCommMonoid A] (f : ℕ → A) (n B c : ℕ)
    (hc : c ≤ B) (hzero : ∀ k, n*B < k → f k=0) :
    (∑ k ∈ Finset.range ((n+1)*B+1), if c ≤ k then f (k-c) else 0)=
      ∑ k ∈ Finset.range (n*B+1), f k := by
  have hcM : c ≤ (n+1)*B+1 := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hsplit : (n+1)*B+1=c+((n+1)*B+1-c) := by omega
  rw [hsplit,Finset.sum_range_add]
  have hfirst : (∑ k ∈ Finset.range c, if c ≤ k then f (k-c) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact if_neg (not_le_of_gt (Finset.mem_range.mp hk))
  rw [hfirst,zero_add]
  have htail : (∑ k ∈ Finset.range ((n+1)*B+1-c), if c ≤ c+k then f (c+k-c) else 0)=
      ∑ k ∈ Finset.range ((n+1)*B+1-c), f k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [if_pos (Nat.le_add_right c k),Nat.add_sub_cancel_left]
  rw [htail]
  symm
  apply Finset.sum_subset
  · apply Finset.range_mono
    rw [Nat.add_mul,Nat.one_mul]
    omega
  · intro k _ hk
    apply hzero
    simp only [Finset.mem_range,not_lt] at hk
    omega

#print axioms shift_sum
end Qatlib.BoundedReceiptSumCandidate
