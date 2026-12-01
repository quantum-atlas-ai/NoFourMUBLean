import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasMaximum
import QatlibOpenQuestions.OpenQuestions.MUB6.BasisColumnsBridge
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix
open QatlibDev.OpenQuestions.MUB6

namespace Qatlib.Tests.MUB6AtlasMaximum

private theorem counts_eq_complete :
    attainableBasisCounts = {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} := by
  ext k
  exact mub_family_exists_iff_complete_bases k

example : IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 ↔
    ¬ ∃ U : Fin 4 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ,
      (∀ k, U k * (U k)ᴴ = 1 ∧ (U k)ᴴ * U k = 1) ∧
      ∀ k l, k ≠ l → ∀ i j, Complex.normSq (((U k)ᴴ * U l) i j) = 1 / 6 :=
  by simpa only [← counts_eq_complete] using greatest_three_iff_no_atlas_quartet

example : AdmitsMatrixFamily (Fin 3 ⊕ Fin 3) 3 :=
  (atlas_family_iff_columns 3).mpr ((mub_family_exists_iff_complete_bases 3).mpr three_complete_bases_exist)

run_cmd
  for name in #[``atlas_family_iff_columns, ``greatest_three_iff_no_atlas_quartet,
      ``three_complete_bases_exist] do
    for axiomName in (← Lean.collectAxioms name) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {name}"

end Qatlib.Tests.MUB6AtlasMaximum
