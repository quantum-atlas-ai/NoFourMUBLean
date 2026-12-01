module

public import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

/-!
# Combining checked T0 atlas shards

oq_supports: mub6
-/

public section

namespace QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

/-- A published T0 index and the target chart map of its source cap. -/
structure Entry where
  seed : ℕ
  cap : ℕ
  group : ℕ
  target : ℕ
  winding : Fin 4 → ℤ
  normal : Fin 5 → ℚ
  image : (Fin 5 → ℝ) → Fin 4 → ℝ

/-- The locator and winding as they appear in the canonical compressed certificate. -/
def Entry.key (r : Entry) : ℕ × ℕ × ℕ × ℕ × List ℤ :=
  (r.seed, r.cap, r.group, r.target, [r.winding 0, r.winding 1, r.winding 2, r.winding 3])

/-- The real transfer conclusion for every point of an entry's homogeneous unit cap. -/
def Entry.Holds (r : Entry) : Prop := ∀ z : Fin 5 → ℝ, (∑ i, (z i)^2) = 2 →
  z 4 = 1 → 0 ≤ ∑ i, (r.normal i : ℝ) * z i → (∑ i, (r.image z i)^2) < 1

/-- Every member of a finite table of verified caps inherits its real transfer theorem. -/
theorem all_certified (certified : List {r : Entry // r.Holds}) :
    ∀ r ∈ certified.map Subtype.val, r.Holds := by
  intro r hr
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr
  exact c.property

/-- Verified adjacent shards combine on the concatenation, including both endpoints' entries. -/
theorem append_holds {left right : List Entry}
    (hl : ∀ r ∈ left, r.Holds) (hr : ∀ r ∈ right, r.Holds) :
    ∀ r ∈ left ++ right, r.Holds := by
  intro r h
  rcases List.mem_append.mp h with h | h
  · exact hl r h
  · exact hr r h

end QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
