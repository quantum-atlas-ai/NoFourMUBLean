import QatlibOpenQuestions.OpenQuestions.MUB6.StageCGrid
import Mathlib.Tactic.FinCases

/-! An adaptive, five-digit grid cover with no enumeration of discarded descendants.
oq_supports: mub6
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.StageCAdaptiveGrid
open StageCGrid (half mid)

/-- The five non-fixed phase coordinates at resolution m. -/
abbrev Cell (m : ℕ) := Fin 5 → Fin m

/-- The first coordinate is identically zero and consumes no grid digit. -/
noncomputable def center {m : ℕ} (b : Cell m) : Fin 6 → ℝ :=
  Fin.cases 0 fun j => mid (b j)

/-- Parent in the original factor-two refinement hierarchy. -/
def up {m : ℕ} (b : Cell (2*m)) : Cell m := fun i => StageCGrid.parent (b i)

/-- The source's closed-box membership, including all subdivision boundaries. -/
def Inside {m : ℕ} (b : Cell m) (β : Fin 6 → ℝ) : Prop :=
  ∀ i, |β i - center b i| ≤ half m

private theorem top_cover (β : Fin 6 → ℝ) (h0 : β 0 = 0) (cube : ∀ i, 0 ≤ β i ∧ β i ≤ 1) :
    ∃ b : Cell 96, Inside b β := by
  obtain ⟨b,_,_,h⟩ := StageCGrid.grid_cover (0:Fin 6) 96 (by decide) β h0 cube
  refine ⟨fun j => b j.succ, fun i => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [center,h0,half]
  · simpa [center, StageCGrid.center] using h j.succ

private theorem up_inside {m : ℕ} (b : Cell (2*m)) (β : Fin 6 → ℝ) (h : Inside b β) :
    Inside (up b) β := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have pad := StageCGrid.child_boundary (b 0)
    have first := h 0
    simp only [center, Fin.cases_zero] at first ⊢
    exact first.trans (by linarith only [pad, abs_nonneg (mid (b 0) - mid (StageCGrid.parent (b 0)))])
  · change |β j.succ - mid (StageCGrid.parent (b j))| ≤ _
    have child : |β j.succ - mid (b j)| ≤ half (2*m) := h j.succ
    calc
      _ ≤ |β j.succ - mid (b j)| + |mid (b j) - mid (StageCGrid.parent (b j))| := abs_sub_le _ _ _
      _ ≤ _ := by linarith only [StageCGrid.child_boundary (b j),child]

/-- A cell at the first rejected level, or a tested terminal cell. -/
inductive Address where
  | coarse (b : Cell 12)
  | second (b : Cell 24)
  | third (b : Cell 48)
  | last (b : Cell 96)

/-- A cell is present only if all strictly coarser ancestors survived. -/
def selected (h12 : Cell 12 → Prop) (h24 : Cell 24 → Prop) (h48 : Cell 48 → Prop) : Address → Prop
  | .coarse b => ¬h12 b
  | .second b => h12 (up b) ∧ ¬h24 b
  | .third b => h12 (up (up b)) ∧ h24 (up b) ∧ ¬h48 b
  | .last b => h12 (up (up (up b))) ∧ h24 (up (up b)) ∧ h48 (up b)

/-- Physical midpoint of a selected leaf. -/
noncomputable def Address.phase : Address → Fin 6 → ℝ
  | .coarse b => center b
  | .second b => center b
  | .third b => center b
  | .last b => center b

/-- Physical half-width of a selected leaf. -/
noncomputable def Address.radius : Address → ℝ
  | .coarse _ => half 12
  | .second _ => half 24
  | .third _ => half 48
  | .last _ => half 96

set_option maxHeartbeats 1000000 in
/-- Every normalized real phase vector lies in a selected cell for any choices of the survivor predicates. -/
theorem cover (h12 : Cell 12 → Prop) (h24 : Cell 24 → Prop) (h48 : Cell 48 → Prop)
    (β : Fin 6 → ℝ) (h0 : β 0 = 0) (cube : ∀ i, 0 ≤ β i ∧ β i ≤ 1) :
    ∃ l : {q : Address // selected h12 h24 h48 q}, 0 ≤ l.val.radius ∧
      ∀ i, |β i - l.val.phase i| ≤ l.val.radius := by
  obtain ⟨b96,h96⟩ := top_cover β h0 cube
  let b48 : Cell 48 := up (m := 48) b96
  let b24 : Cell 24 := up (m := 24) b48
  let b12 : Cell 12 := up (m := 12) b24
  have h48' : Inside b48 β := up_inside (m := 48) b96 β h96
  have h24' : Inside b24 β := up_inside (m := 24) b48 β h48'
  have h12' : Inside b12 β := up_inside (m := 12) b24 β h24'
  by_cases a : h12 b12
  · by_cases b : h24 b24
    · by_cases c : h48 b48
      · refine ⟨⟨.last b96, ⟨a,b,c⟩⟩, ?_, h96⟩
        norm_num [Address.radius,half]
      · refine ⟨⟨.third b48, ⟨a,b,c⟩⟩, ?_, h48'⟩
        norm_num [Address.radius,half]
    · refine ⟨⟨.second b24, ⟨a,b⟩⟩, ?_, h24'⟩
      norm_num [Address.radius,half]
  · refine ⟨⟨.coarse b12, a⟩, ?_, h12'⟩
    norm_num [Address.radius,half]

/-- Every adaptive leaf has its first phase fixed exactly. -/
theorem fixed (q : Address) : q.phase 0 = 0 := by cases q <;> rfl

end QatlibOpenQuestions.MUB6.StageCAdaptiveGrid
