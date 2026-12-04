module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0RefinedCover

/-! Check an ordinary graph owner or a refined parent named by one terminal hint.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0HintOwner
open StageCRefinedTree Seed0RefinedCover

/-- Test all five free coordinates of a record from the fourteen-parent catalogue. -/
def same (k : Ticks) (p : Ticks × Tree) : Bool :=
  (List.finRange 5).all fun j => decide (k j = p.1 j)

/-- The integer after the two tag bits selects a graph label or a refinement record. -/
def tagged (n : ℕ) (k : Ticks) : Bool :=
  if h : n < 741 then test 1 k ⟨n,h⟩
  else ((catalog[n-741]?).map (same k)).getD false

/-- A terminal is accepted by a true physical radius comparison or an enumerated refinement. -/
def eligible (k : Ticks) : Bool := (List.finRange 741).any (test 1 k) || catalog.any (same k)

theorem sound (n : ℕ) (k : Ticks) (ok : tagged n k = true) : eligible k = true := by
  simp only [eligible,Bool.or_eq_true,List.any_eq_true]
  unfold tagged at ok
  split at ok
  next h => exact Or.inl ⟨⟨n,h⟩,by simp,ok⟩
  next _ =>
    cases hit : catalog[n-741]? with
    | none => simp [hit] at ok
    | some p =>
      exact Or.inr ⟨p,List.mem_of_getElem? hit,by simpa only [hit,Option.map_some,Option.getD_some] using ok⟩

/-- The accepted refinement has exactly the decoded terminal midpoint; equality is pointwise. -/
theorem classify (k : Ticks) (ok : eligible k = true) :
    (∃ i : Fin 741, test 1 k i = true) ∨ (∃ p ∈ catalog, k = p.1) := by
  simp only [eligible,Bool.or_eq_true,List.any_eq_true] at ok
  rcases ok with ⟨i,_,hi⟩ | ⟨p,hp,hs⟩
  · exact Or.inl ⟨i,hi⟩
  · refine Or.inr ⟨p,hp,funext fun j => ?_⟩
    exact of_decide_eq_true (List.all_eq_true.mp hs j (by simp))

end QatlibOpenQuestions.MUB6.Seed0HintOwner
