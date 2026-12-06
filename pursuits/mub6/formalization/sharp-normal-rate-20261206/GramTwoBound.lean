module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInversePerturbation
import Lean.Util.CollectAxioms

/-!
# A two-column Gram criterion
oq_supports: mub6
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0

theorem gram_two_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hbc : b ^ 2 ≤ a * c)
    (x y : ℝ) : 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  rcases ha.eq_or_lt with rfl | hapos
  · have hb0 : b^2≤0 := by simpa using hbc
    have hb : b = 0 := sq_eq_zero_iff.mp (le_antisymm hb0 (sq_nonneg b))
    rw [hb]
    nlinarith only [mul_nonneg hc (sq_nonneg y)]
  · have hmul : 0 ≤ a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by
      calc
        0 ≤ (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hbc) (sq_nonneg y))
        _ = a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by ring
    exact nonneg_of_mul_nonneg_right hmul hapos

private theorem energy_fin_two {m : Type*} [Fintype m] (A : Matrix m (Fin 2) ℝ)
    (v : Fin 2 → ℝ) :
    energy (A *ᵥ v) =
      (∑ i, (A i 0) ^ 2) * (v 0) ^ 2 +
      2 * (∑ i, A i 0 * A i 1) * v 0 * v 1 +
      (∑ i, (A i 1) ^ 2) * (v 1) ^ 2 := by
  simp only [energy,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  calc
    _ = ∑ i, ((A i 0)^2*(v 0)^2 + 2*(A i 0*A i 1)*v 0*v 1 + (A i 1)^2*(v 1)^2) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]

private theorem energy_vec_fin_two (v : Fin 2 → ℝ) : energy v = (v 0) ^ 2 + (v 1) ^ 2 := by
  simp [energy, Fin.sum_univ_two]

/-- The two principal-minor conditions give the Euclidean operator norm bound. -/
theorem op_of_gram_two {m : Type*} [Fintype m] (A : Matrix m (Fin 2) ℝ) (gamma : ℝ)
    (hgamma : 0 ≤ gamma)
    (ha : 0 ≤ gamma ^ 2 - ∑ i, (A i 0) ^ 2)
    (hc : 0 ≤ gamma ^ 2 - ∑ i, (A i 1) ^ 2)
    (hbc : (-∑ i, A i 0 * A i 1) ^ 2 ≤
      (gamma ^ 2 - ∑ i, (A i 0) ^ 2) * (gamma ^ 2 - ∑ i, (A i 1) ^ 2)) :
    Op A gamma := by
  intro v
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg hgamma (length_nonneg v))).mp
  rw [mul_pow, square_length, square_length, energy_vec_fin_two]
  have h := gram_two_nonneg ha hc hbc (v 0) (v 1)
  calc
    energy (A *ᵥ v) = _ := energy_fin_two A v
    _ = gamma ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2) -
      ((gamma ^ 2 - ∑ i, (A i 0) ^ 2) * (v 0) ^ 2 +
        2 * (-∑ i, A i 0 * A i 1) * v 0 * v 1 +
        (gamma ^ 2 - ∑ i, (A i 1) ^ 2) * (v 1) ^ 2) := by ring
    _ ≤ gamma ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2) := by linarith only [h]

#print axioms op_of_gram_two
run_cmd do
  for n in [``gram_two_nonneg,``op_of_gram_two] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0
