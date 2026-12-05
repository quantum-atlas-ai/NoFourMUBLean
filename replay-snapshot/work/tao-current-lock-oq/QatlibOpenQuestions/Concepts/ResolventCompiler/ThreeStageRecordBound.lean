module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

/-! OQ local candidate. A finite good-record argument for the coherent
three-stage construction. The circuit need not test whether a record is
good. Unrestricted later success is nonnegative; only good records need
a conditional average guarantee. This is a probability lemma, not yet
an instantiation by the CARE words. -/
set_option autoImplicit false
namespace Qatlib.ThreeStageRecordBoundCandidate

theorem pointwise_transfer (p q b : ℝ) (hp : p ≤ 1) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (hgood : 1/8 ≤ p → b ≤ q) : b*(8*p-1) ≤ 7*q := by
  by_cases h : 1/8 ≤ p
  · have hg := hgood h
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hp)]
  · have hl : 8*p-1 ≤ 0 := by linarith
    exact (mul_nonpos_of_nonneg_of_nonpos hb hl).trans (by positivity)

theorem weighted_transfer {I : Type} [Fintype I]
    (w p q : I → ℝ) (b : ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1)
    (hp : ∀ i, p i ≤ 1) (hq : ∀ i, 0 ≤ q i) (hb : 0 ≤ b)
    (hmean : 1/4 ≤ ∑ i, w i*p i) (hgood : ∀ i, 1/8 ≤ p i → b ≤ q i) :
    b/7 ≤ ∑ i, w i*q i := by
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => mul_le_mul_of_nonneg_left (pointwise_transfer (p i) (q i) b (hp i) (hq i) hb (hgood i)) (hw i))
  have he : (∑ i, w i*(b*(8*p i-1)))=b*(8*(∑ i, w i*p i)-1) := by
    calc
      _ = ∑ i, (8*b*(w i*p i)-b*w i) := Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hs]; ring
  have hr : (∑ i, w i*(7*q i))=7*(∑ i, w i*q i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [he,hr] at hsum
  nlinarith [mul_nonneg hb (sub_nonneg.mpr hmean)]

theorem three_stage {I J : Type} [Fintype I] [Fintype J]
    (w : I → ℝ) (v : J → ℝ) (p : I → ℝ) (q r : I → J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i=1)
    (hv : ∀ j, 0 ≤ v j) (hv1 : ∑ j, v j=1)
    (hp : ∀ i, p i ≤ 1) (hq : ∀ i j, q i j ≤ 1) (hr : ∀ i j, 0 ≤ r i j)
    (hfirst : 1/4 ≤ ∑ i, w i*p i)
    (hsecond : ∀ i, 1/8 ≤ p i → 1/4 ≤ ∑ j, v j*q i j)
    (hthird : ∀ i j, 1/8 ≤ p i → 1/8 ≤ q i j → 1/4 ≤ r i j) :
    (1/196 : ℝ) ≤ ∑ i, w i*(∑ j, v j*r i j) := by
  have hinner (i : I) (hi : 1/8 ≤ p i) : (1/28 : ℝ) ≤ ∑ j, v j*r i j := by
    have h := weighted_transfer v (q i) (r i) (1/4) hv hv1 (hq i) (hr i) (by norm_num)
      (hsecond i hi) (fun j hj => hthird i j hi hj)
    norm_num at h ⊢
    exact h
  have h := weighted_transfer w p (fun i => ∑ j, v j*r i j) (1/28) hw hw1 hp
    (fun i => Finset.sum_nonneg (fun j _ => mul_nonneg (hv j) (hr i j))) (by norm_num) hfirst hinner
  norm_num at h ⊢
  exact h

#print axioms weighted_transfer
#print axioms three_stage
end Qatlib.ThreeStageRecordBoundCandidate
