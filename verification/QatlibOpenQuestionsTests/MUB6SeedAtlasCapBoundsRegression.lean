module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCapBounds

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas

/-- Each concrete seed covers all real points of its radius sphere. -/
example : ∀ caps ∈ [seed2747Caps, seed2762Caps, seed2763Caps, seed2772Caps],
    ∀ (r : ℝ), 0 < r → ∀ w : Fin 4 → ℝ,
    w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = r ^ 2 → HitsSome r w caps := by
  intro caps h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact seed2747_covers
  · exact seed2762_covers
  · exact seed2763_covers
  · exact seed2772_covers

#print axioms seed2747_covers
#print axioms seed2762_covers
#print axioms seed2763_covers
#print axioms seed2772_covers
