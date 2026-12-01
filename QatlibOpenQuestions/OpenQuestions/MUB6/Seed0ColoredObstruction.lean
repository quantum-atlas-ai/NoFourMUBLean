module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PhysicalColoring
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PhysicalGraph
import Lean.Util.CollectAxioms

/-! The original five-color covers reduce the physical seed-0 exclusion to the
separately replayed integer row certificates and the explicit label hypotheses.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem no_two_with_source_colors (rows : RowRange 0 741)
    (A B : Fin 6 → Fin 6 → ℂ)
    (labelA : ∀ i, ∃ l : Fin 741, (label l).contains (A i))
    (labelB : ∀ i, ∃ l : Fin 741, (label l).contains (B i))
    (orthA : ∀ i j, i ≠ j → ∑ k, star (A i k)*A j k = 0)
    (orthB : ∀ i j, i ≠ j → ∑ k, star (B i k)*B j k = 0) :
    ¬ ∀ i j, Complex.normSq (∑ k, star (A i k)*B j k) = 6 :=
  no_two_from_seed_coloring PhysicalColoring.actual rows A B labelA labelB orthA orthB

#print axioms no_two_with_source_colors
run_cmd do
  for n in [``PhysicalColoring.actual, ``no_two_with_source_colors] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
