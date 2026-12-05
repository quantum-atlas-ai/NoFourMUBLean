module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCRefinedTree
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PhaseLabels
import Lean.Util.CollectAxioms

/-! All fourteen seed-zero parents which need additional subdivision in the hinted leaf tree.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
namespace QatlibOpenQuestions.MUB6.Seed0RefinedCover
open StageCRefinedTree StageCRefinedLabels Seed0Support

/-- One of the 741 source graph labels contains this refined box with its full ball of perturbations. -/
def test (s : ℕ) (k : Ticks) (i : Fin 741) : Bool :=
  accepts s (defect (offsets s (Fin.cases 0 k) (label i).center)) (label i).radius

/-- Read the terminal owner in lexicographic child order. -/
def block (owners : List (Fin 741)) : Tree :=
  .node fun b => .leaf (owners.getD (slot b) 0)

/-- Read the subtree in lexicographic child order. -/
def branch (children : List Tree) : Tree :=
  .node fun b => children.getD (slot b) (.leaf 0)

/-- The source addresses that need geometric refinement, and every actual child label. -/
def catalog : List (Ticks × Tree) := [
  (![51, 19, 91, 101, 39], block [127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127]),
  (![83, 107, 127, 51, 91], block [285, 285, 288, 291, 285, 285, 288, 291, 288, 288, 288, 288, 288, 288, 288, 288, 288, 291, 291, 291, 288, 321, 291, 292, 288, 288, 288, 288, 288, 288, 288, 288]),
  (![7, 183, 95, 33, 93], branch [.leaf 72, .leaf 72, .leaf 72, .leaf 73, .leaf 72, .leaf 72, .leaf 72, block [72, 72, 72, 73, 72, 72, 72, 73, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72], .leaf 72, .leaf 72, .leaf 72, .leaf 72, .leaf 72, .leaf 72, .leaf 72, .leaf 72, .leaf 71, .leaf 72, .leaf 71, .leaf 72, .leaf 72, .leaf 72, .leaf 72, .leaf 72, .leaf 71, .leaf 72, .leaf 71, .leaf 72, .leaf 72, .leaf 72, .leaf 72, .leaf 72]),
  (![41, 51, 79, 107, 135], block [146, 140, 146, 140, 146, 141, 149, 149, 146, 140, 146, 140, 146, 146, 149, 146, 146, 146, 149, 146, 149, 146, 149, 149, 146, 146, 146, 146, 146, 146, 149, 146]),
  (![41, 53, 79, 107, 135], block [146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146]),
  (![41, 51, 79, 107, 137], block [140, 140, 140, 140, 141, 141, 146, 141, 140, 140, 140, 140, 141, 141, 146, 146, 141, 141, 146, 146, 141, 141, 146, 146, 146, 141, 146, 146, 141, 141, 146, 146]),
  (![61, 177, 119, 157, 137], block [233, 237, 233, 237, 233, 237, 233, 236, 237, 237, 237, 237, 238, 237, 238, 238, 233, 237, 233, 237, 233, 237, 233, 236, 237, 237, 237, 237, 238, 238, 238, 238]),
  (![161, 93, 9, 145, 139], block [596, 596, 596, 596, 597, 597, 597, 597, 596, 596, 596, 596, 597, 597, 597, 597, 596, 596, 596, 596, 597, 597, 597, 597, 596, 596, 596, 596, 597, 597, 597, 597]),
  (![161, 93, 9, 147, 139], block [597, 596, 597, 597, 597, 597, 597, 597, 597, 596, 603, 597, 597, 597, 603, 597, 597, 596, 603, 597, 597, 597, 603, 597, 602, 596, 603, 596, 603, 597, 603, 597]),
  (![61, 171, 115, 155, 139], block [234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234]),
  (![153, 21, 145, 113, 143], block [572, 572, 575, 575, 572, 572, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 572, 572, 576, 576, 572, 572, 576, 576, 575, 575, 575, 576, 575, 576, 576, 576]),
  (![109, 127, 11, 103, 167], block [413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 414, 414, 414, 413, 413, 413, 413, 413, 414, 413, 413, 413, 414, 413, 413, 413, 414, 414, 414, 413]),
  (![109, 127, 11, 103, 169], block [413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413, 413]),
  (![59, 133, 147, 107, 175], block [220, 220, 220, 226, 220, 220, 220, 220, 224, 224, 224, 226, 224, 229, 229, 228, 220, 220, 220, 220, 220, 220, 220, 220, 224, 224, 224, 224, 220, 224, 224, 224])]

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
