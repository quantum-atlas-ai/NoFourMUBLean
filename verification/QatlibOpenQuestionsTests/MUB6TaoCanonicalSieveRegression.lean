module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoCanonicalSieve
import Lean.Util.CollectAxioms

/-! Audit the original row order and continuous endpoints of the Tao sieve.
oq_supports: mub6
-/

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6
open TaoRefined
open TaoLinearEdge

example (h12 : PhysicalTwelve) (h24 : PhysicalClassification level24)
    (h48 : PhysicalClassification level48) (h96 : PhysicalClassification level96)
    (w : Fin 6 → Fin 6 → ℂ) (flat : ∀ i j, ‖w i j‖ = 1)
    (ub : ∀ i, ColumnUnbiased (w i)) : ¬ ∀ i j, i ≠ j → ∑ k, star (w i k)*w j k = 0 :=
  no_unbiased_basis_of_classifications h12 h24 h48 h96 w flat ub

run_cmd do
  for n in [``TaoTerminal.Published.source_member, ``TaoTerminalBox.vector_of_matching_digits,
      ``label_of_terminal, ``no_unbiased_basis_of_classifications] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} uses {a}"
