module

import QatlibOpenQuestions.OpenQuestions.MUB6.StageCSeed0Graph
import Mathlib.Data.Fintype.Sum
import Lean.Util.CollectAxioms

/-! # The finite two-clique claim on the source's six-dimensional sum index. -/

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover.Seed0

example : ¬ ∃ A B : (Fin 3 ⊕ Fin 3) → Fin 741, Function.Injective A ∧ Function.Injective B ∧
    (∀ i j, i ≠ j → (orth (A i)).testBit (A j).val = true) ∧
    (∀ i j, i ≠ j → (orth (B i)).testBit (B j).val = true) ∧
    ∀ i j, (cross (A i)).testBit (B j).val = true :=
  no_two_cliques (by decide)

run_cmd do
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in [``masks_independent, ``neighborhoods_covered,
      ``no_clique_in_cross, ``no_two_cliques] do
    for axiomName in (← Lean.collectAxioms theoremName) do
      unless axiomName ∈ permitted do
        throwError "{theoremName} uses {axiomName}"
