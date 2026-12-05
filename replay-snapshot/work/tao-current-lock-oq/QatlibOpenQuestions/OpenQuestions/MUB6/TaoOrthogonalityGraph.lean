import QatlibOpenQuestions.OpenQuestions.MUB6.TaoOrthogonalityGraphData
import Mathlib.Data.Fintype.Card

/-!
oq_supports: mub6

Finite end of the Tao third-basis exclusion. The continuous statement requires a
separate proof mapping every candidate vector and orthogonal pair to these labels.
-/

set_option autoImplicit false

namespace Qatlib.MUB.TaoGraph

/-- The possible-orthogonality graph from the 155 labels in the Tao interval computation. -/
def Adjacent (a b : Fin 155) : Prop := (a, b) ∈ edges ∨ (b, a) ∈ edges

/-- Look up the proposed colour of a published label. -/
def colour (v : Fin 155) : Fin 3 := colours[v.val]?.getD 0

/-- Every published edge has endpoints of different colours. -/
theorem colours_separate_edges : ∀ a b, Adjacent a b → colour a ≠ colour b := by
  have checked : edges.all (fun e => decide (colour e.1 ≠ colour e.2)) = true := by
    decide +kernel
  intro a b hab
  rcases hab with h | h
  · exact of_decide_eq_true (List.all_eq_true.mp checked (a, b) h)
  · exact Ne.symm (of_decide_eq_true (List.all_eq_true.mp checked (b, a) h))

/-- The colours of a clique inject into the colour set. -/
private theorem size_of_proper_colouring {V : Type*} {n k : ℕ} (c : V → Fin k)
    (adj : V → V → Prop) (proper : ∀ a b, adj a b → c a ≠ c b)
    (f : Fin n → V) (h : Pairwise (fun i j => adj (f i) (f j))) : n ≤ k := by
  have hinj : Function.Injective (fun i => c (f i)) := by
    intro i j hcol
    by_contra hne
    exact (proper (f i) (f j) (@h i j hne)) hcol
  simpa using Fintype.card_le_of_injective _ hinj

/-- Every indexed clique of labels has cardinality at most three. -/
theorem clique_size_le_three {n : ℕ} (f : Fin n → Fin 155)
    (h : Pairwise (fun i j => Adjacent (f i) (f j))) : n ≤ 3 :=
  size_of_proper_colouring colour Adjacent colours_separate_edges f h

/-- Six pairwise orthogonal positions cannot map to a clique in this graph. -/
theorem no_six_clique : ¬ ∃ f : Fin 6 → Fin 155, Pairwise (fun i j => Adjacent (f i) (f j)) := by
  rintro ⟨f, h⟩
  exact (by decide : ¬ 6 ≤ 3) (clique_size_le_three f h)

/-- A labelling that sends orthogonality to the certified possible edges rules out a six-vector basis. -/
theorem no_basis_of_labels {V : Type*} (label : V → Fin 155) (orthogonal : V → V → Prop)
    (compat : ∀ v w, orthogonal v w → Adjacent (label v) (label w)) :
    ¬ ∃ v : Fin 6 → V, Pairwise (fun i j => orthogonal (v i) (v j)) := by
  rintro ⟨v, h⟩
  apply no_six_clique
  refine ⟨label ∘ v, ?_⟩
  intro i j hij
  exact compat (v i) (v j) (@h i j hij)

end Qatlib.MUB.TaoGraph
