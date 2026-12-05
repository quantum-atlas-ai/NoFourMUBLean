import MUB6Joint.FirstArithmetic.Labels
import QatlibOpenQuestions.OpenQuestions.MUB6.StageCRefinedTree
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PhaseLabels
import Lean.Util.CollectAxioms

/-! All fourteen seed-zero parents which need additional subdivision in the hinted leaf tree.
oq_supports: mub6
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
namespace QatlibOpenQuestions.MUB6.Seed0RefinedCover
open StageCRefinedTree StageCRefinedLabels Seed0Support









/-- All 479 terminal sub-boxes satisfy the exact radius test of their respective original owner. -/
theorem verified : catalog.all (fun p => check test p.2 1 p.1) = true := by decide +kernel

/-- Every point of any recorded parent lies in a checked sub-box with an actual graph label. -/
theorem covered (p : Ticks × Tree) (hp : p ∈ catalog) (v : Fin 5 → ℝ) (hv : Inside 1 p.1 v) :
    ∃ s k i, Inside s k v ∧ accepts s
      (defect (offsets s (Fin.cases 0 k) (label i).center)) (label i).radius = true := by
  have ok := List.all_eq_true.mp verified p hp
  exact covers p.2 _ 1 p.1 v hv (check_sound p.2 test 1 p.1 ok)

#print axioms covered
run_cmd do
  for ax in ← Lean.collectAxioms ``covered do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.Seed0RefinedCover
