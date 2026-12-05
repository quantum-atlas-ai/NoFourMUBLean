module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportGraphChecks
import Lean.Util.CollectAxioms

/-! The 741 actual phase labels of seed 0 have no compatible pair of six-cliques
already before the joint filter.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem no_two_support_cliques {ι : Type*} [Fintype ι] [Nonempty ι] (hι : 5 < Fintype.card ι) :
    ¬ ∃ A B : ι → Fin 741,
      (∀ i j, i ≠ j → (orth (A i)).testBit (A j).val = true) ∧
      (∀ i j, i ≠ j → (orth (B i)).testBit (B j).val = true) ∧
      ∀ i j, (cross (A i)).testBit (B j).val = true :=
  (show Verified from ⟨masks_checked, symmetry_checked, covers_checked, actual_domains⟩).no_two hι

#print axioms no_two_support_cliques
run_cmd
  for ax in (← Lean.collectAxioms ``no_two_support_cliques) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in seed-0 support graph: {ax}"

end QatlibOpenQuestions.MUB6.Seed0Support
