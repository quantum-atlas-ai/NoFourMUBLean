module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterPilot

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas.Center
open QatlibOpenQuestions.MUB6.SeedAtlas.Center.Seed0
open scoped Matrix

/-- For both original sides, any point residual and tube Jacobian inside the recorded
intervals have the stated strict Newton-ball margin and row bounds. -/
example (c : Side) (side : c = horizontal ∨ c = vertical) (F : Fin 6 → ℝ)
    (J : Matrix (Fin 6) (Fin 6) ℝ)
    (hf : ∀ k, (c.f k).Contains (c.df * F k))
    (hj : ∀ k j, (c.j k j).Contains (c.dj * J k j)) :
    0 ≤ c.b ∧ 0 ≤ c.q ∧ c.q < 1 ∧ 0 < c.ε ∧ c.b + c.q * c.ε < c.ε ∧
    (∀ i, |(c.Y *ᵥ F) i| ≤ c.b) ∧
    (∀ i, (∑ j, |((1 : Matrix (Fin 6) (Fin 6) ℝ) - c.Y * J) i j|) ≤ c.q) := by
  apply c.bounds _ F J hf hj
  rcases side with rfl | rfl
  · exact horizontal_checks
  · exact vertical_checks

#print axioms Side.bounds
#print axioms horizontal_checks
#print axioms vertical_checks
