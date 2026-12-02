module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0ColoredObstruction
import Lean.Util.CollectAxioms

/-! Audit the actual masks and the remaining source row premise of the continuous consumer.
oq_supports: mub6
-/

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6.Seed0Support

example (rows : RowRange 0 741)
    (A B : Fin 6 → Fin 6 → ℂ)
    (labelA : ∀ i, ∃ l : Fin 741, (label l).contains (A i))
    (labelB : ∀ i, ∃ l : Fin 741, (label l).contains (B i))
    (orthA : ∀ i j, i ≠ j → ∑ k, star (A i k)*A j k = 0)
    (orthB : ∀ i j, i ≠ j → ∑ k, star (B i k)*B j k = 0) :
    ¬ ∀ i j, Complex.normSq (∑ k, star (A i k)*B j k) = 6 :=
  no_two_with_source_colors rows A B labelA labelB orthA orthB

run_cmd do
  for n in [``PhysicalColoring.actual, ``no_two_with_source_colors] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"
