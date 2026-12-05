module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPolarPilot

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

/-- Every real boundary direction of seed 2764 has a cap index in the original order. -/
example {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ} (hw : Real.sqrt (∑ i, w i ^ 2) = r) :
    ∃ j : Fin 6, (seed2764Caps j).Hits r w :=
  seed2764_polar_covers hr hw

#print axioms hits_of_directed_neighbors
#print axioms hits_of_integer_neighbors
#print axioms seed2764_polar_covers
