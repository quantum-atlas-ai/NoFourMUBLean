import QatlibOpenQuestions.OpenQuestions.MUB6.TaoOrthogonalityGraph
import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLabelRadius
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Strict finite consumers of the possible-orthogonality graph of the Tao record. -/

namespace QatlibOpenQuestionsTests

open Qatlib.MUB.TaoGraph

example : edges.length = 70 ∧ colours.size = 155 := by decide +kernel

example : maximumNumerators.foldl max 0 = 48 := by decide +kernel

example (label : Fin 155) : actualLabelRadius label < 1 / 10 :=
  actualLabelRadius_lt_tenth label

example {n : ℕ} (f : Fin n → Fin 155)
    (h : ∀ ⦃i j⦄, i ≠ j → Adjacent (f i) (f j)) : n ≤ 3 :=
  clique_size_le_three f h

example : ¬ ∃ f : Fin 6 → Fin 155, ∀ ⦃i j⦄, i ≠ j → Adjacent (f i) (f j) :=
  no_six_clique

open Lean in
run_cmd do
  for target in #[``colours_separate_edges, ``clique_size_le_three, ``no_basis_of_labels, ``actualLabelRadius_lt_tenth] do
    for axiomName in ← collectAxioms target do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{target} depends on {axiomName}"

end QatlibOpenQuestionsTests
