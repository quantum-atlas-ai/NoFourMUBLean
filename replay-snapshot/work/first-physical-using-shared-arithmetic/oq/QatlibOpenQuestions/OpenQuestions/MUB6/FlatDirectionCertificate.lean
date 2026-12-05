module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FlatnessExpansion
public import QatlibOpenQuestions.OpenQuestions.MUB6.NegativeWeights
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace QatlibDev.OpenQuestions.MUB6

/-- Exact flatness forces the one-sided directional bound. The linear and
remainder support bounds are separate inputs; no direction-selection
algorithm or floating-point arithmetic is trusted here. -/
theorem flat_direction_bound {ι : Type} [Fintype ι]
    (D J R : ι → ℂ) (y : ι → ℝ) (L E m z2 : ℝ)
    (hFlat : ∀ i, Complex.normSq (D i + J i + R i) = 1)
    (hLinear : (∑ i, -(y i * (star (D i) * J i).re)) ≤ L)
    (hRemainder : (∑ i, -(y i * (star (D i) * R i).re)) ≤ E)
    (hm : 0 ≤ m) (hy : ∀ i, -y i ≤ m)
    (hZ : (∑ i, Complex.normSq (J i + R i)) ≤ z2) :
    (∑ i, y i * ((Complex.normSq (D i) - 1) / 2)) ≤
      L + E + m * z2 / 2 := by
  have hEntry (i : ι) :
      y i * ((Complex.normSq (D i) - 1) / 2) =
        -(y i * (star (D i) * J i).re) +
        -(y i * (star (D i) * R i).re) -
        y i * Complex.normSq (J i + R i) / 2 := by
    have h := flatness_expansion (D i) (J i) (R i) (hFlat i)
    calc
      _ = y i * (-(star (D i) * J i).re - (star (D i) * R i).re -
          Complex.normSq (J i + R i) / 2) := by
        congr 1
        linarith
      _ = _ := by ring
  have hSum : (∑ i, y i * ((Complex.normSq (D i) - 1) / 2)) =
      (∑ i, -(y i * (star (D i) * J i).re)) +
      (∑ i, -(y i * (star (D i) * R i).re)) -
      (∑ i, y i * Complex.normSq (J i + R i)) / 2 := by
    simp_rw [hEntry]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [hSum]
  have hQuadratic := negative_weight_quadratic_bound y (fun i => J i + R i) m z2 hm hy hZ
  linarith

/-- A strict, certified violation excludes every flat completion subject to
these support bounds. Equality retains the candidate. This is a local
certificate, not an assertion of an exhaustive global cover. -/
theorem not_flat_of_direction_violation {ι : Type} [Fintype ι]
    (D J R : ι → ℂ) (y : ι → ℝ) (L E m z2 : ℝ)
    (hLinear : (∑ i, -(y i * (star (D i) * J i).re)) ≤ L)
    (hRemainder : (∑ i, -(y i * (star (D i) * R i).re)) ≤ E)
    (hm : 0 ≤ m) (hy : ∀ i, -y i ≤ m)
    (hZ : (∑ i, Complex.normSq (J i + R i)) ≤ z2)
    (hViolation : L + E + m * z2 / 2 <
      (∑ i, y i * ((Complex.normSq (D i) - 1) / 2))) :
    ¬ (∀ i, Complex.normSq (D i + J i + R i) = 1) := by
  intro hFlat
  exact (not_lt_of_ge (flat_direction_bound D J R y L E m z2 hFlat
    hLinear hRemainder hm hy hZ)) hViolation

end QatlibDev.OpenQuestions.MUB6
