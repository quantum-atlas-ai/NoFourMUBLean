module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0ColoredObstruction
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.AllRows
import Lean.Util.CollectAxioms

/-! Downstream consumer of the complete triangular edge table and its independent
coloring. Each actual vector must belong to one of the seed-0 terminal label balls.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem no_two_bases_in_actual_labels (A B : Fin 6 → Fin 6 → ℂ)
    (labelA : ∀ i, ∃ l : Fin 741, (label l).contains (A i))
    (labelB : ∀ i, ∃ l : Fin 741, (label l).contains (B i))
    (orthA : ∀ i j, i ≠ j → ∑ k, star (A i k)*A j k = 0)
    (orthB : ∀ i j, i ≠ j → ∑ k, star (B i k)*B j k = 0) :
    ¬ ∀ i j, Complex.normSq (∑ k, star (A i k)*B j k) = 6 :=
  no_two_with_source_colors all_rows A B labelA labelB orthA orthB

#print axioms no_two_bases_in_actual_labels
run_cmd do
  for a in ← Lean.collectAxioms ``no_two_bases_in_actual_labels do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
