module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IntegerEdges
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportGraphLogic
import Lean.Util.CollectAxioms

/-! The completed seed-0 scalar graph and all physical pair bounds exclude two unbiased bases
whose columns lie in the published labels.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

private theorem present {b : Bool} (h : b = false → False) : b = true := by
  cases b <;> simp_all

theorem no_two_from_seed_labels (C : Verified) (rows : RowRange 0 741)
    (A B : Fin 6 → Fin 6 → ℂ)
    (labelA : ∀ i, ∃ l : Fin 741, (label l).contains (A i))
    (labelB : ∀ i, ∃ l : Fin 741, (label l).contains (B i))
    (orthA : ∀ i j, i ≠ j → ∑ k, star (A i k)*A j k = 0)
    (orthB : ∀ i j, i ≠ j → ∑ k, star (B i k)*B j k = 0) :
    ¬ ∀ i j, Complex.normSq (∑ k, star (A i k)*B j k) = 6 := by
  intro crossAB
  choose a ha using labelA
  choose b hb using labelB
  apply C.no_two (ι := Fin 6) (by decide)
  refine ⟨a,b,?_,?_,?_⟩
  · intro i j ne
    apply present
    exact fun absent => ((labels_of_complete_range rows _ _ _ _ (ha i) (ha j)).1 absent) (orthA i j ne)
  · intro i j ne
    apply present
    exact fun absent => ((labels_of_complete_range rows _ _ _ _ (hb i) (hb j)).1 absent) (orthB i j ne)
  · intro i j
    apply present
    exact fun absent => ((labels_of_complete_range rows _ _ _ _ (ha i) (hb j)).2 absent) (crossAB i j)

#print axioms no_two_from_seed_labels
run_cmd do
  for a in ← Lean.collectAxioms ``no_two_from_seed_labels do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
