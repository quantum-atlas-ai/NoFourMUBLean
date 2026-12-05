module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FlatDirectionCertificate

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace QatlibDev.OpenQuestions.MUB6

/-- Real seed equations and complex flatness share one separating direction.
The joint support bounds retain cancellation between the two blocks. -/
theorem seed_flat_direction_bound
    {σ ι : Type} [Fintype σ] [Fintype ι]
    (c j r x : σ → ℝ)
    (D J R : ι → ℂ) (y : ι → ℝ)
    (L E m z2 : ℝ)
    (hSeed : ∀ s, c s + j s + r s = 0)
    (hFlat : ∀ i, Complex.normSq (D i + J i + R i) = 1)
    (hLinear :
      (∑ s, -(x s * j s)) +
        (∑ i, -(y i * (star (D i) * J i).re)) ≤ L)
    (hRemainder :
      (∑ s, -(x s * r s)) +
        (∑ i, -(y i * (star (D i) * R i).re)) ≤ E)
    (hm : 0 ≤ m) (hy : ∀ i, -y i ≤ m)
    (hZ : (∑ i, Complex.normSq (J i + R i)) ≤ z2) :
    (∑ s, x s * c s) +
      (∑ i, y i * ((Complex.normSq (D i) - 1) / 2)) ≤
        L + E + m * z2 / 2 := by
  have hSeedEntry (s : σ) :
      x s * c s = -(x s * j s) + -(x s * r s) := by
    have hc : c s = -j s - r s := by
      linarith [hSeed s]
    rw [hc]
    ring
  have hSeedSum :
      (∑ s, x s * c s) =
        (∑ s, -(x s * j s)) +
        (∑ s, -(x s * r s)) := by
    simp_rw [hSeedEntry]
    rw [Finset.sum_add_distrib]
  have hLinearFlat :
      (∑ i, -(y i * (star (D i) * J i).re)) ≤
        L - (∑ s, -(x s * j s)) := by
    linarith [hLinear]
  have hRemainderFlat :
      (∑ i, -(y i * (star (D i) * R i).re)) ≤
        E - (∑ s, -(x s * r s)) := by
    linarith [hRemainder]
  have hFlatBound := flat_direction_bound D J R y
    (L - (∑ s, -(x s * j s)))
    (E - (∑ s, -(x s * r s)))
    m z2 hFlat hLinearFlat hRemainderFlat hm hy hZ
  linarith [hSeedSum, hFlatBound]

end QatlibDev.OpenQuestions.MUB6
