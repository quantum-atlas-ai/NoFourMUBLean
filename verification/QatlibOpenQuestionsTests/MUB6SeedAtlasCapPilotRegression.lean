module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCapPilot

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas

/-- The published caps of seed 1892 cover arbitrary real boundary points. -/
example {w : Fin 4 → ℝ} {r : ℝ} (hr : 0 < r)
    (hw : Real.sqrt (∑ i, w i ^ 2) = r) : ∃ c ∈ seed1892TreeCaps.toList, c.Hits r w :=
  seed1892_tree_covers.exists_cap hr hw

#print axioms seed1892_tree_covers
