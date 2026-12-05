import json
from pathlib import Path
v=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-certified-cubic-20261202')/'QatlibOpenQuestions/OpenQuestions/MUB6'
pairs=[]
for f in sorted(Path('canonical-hints').glob('slab-*.json')):
 for u,proof in json.loads(f.read_text())[1]:
  if isinstance(proof,list):pairs.append((u,proof))
assert len(pairs)==14
def tree(t):
 if isinstance(t,int):return '.leaf '+str(t)
 if all(isinstance(v,int) for v in t):
  return 'block ['+', '.join(map(str,t))+']'
 return 'branch ['+', '.join(tree(v) for v in t)+']'
body="""module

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
def cases : List (Ticks × Tree) := [
"""
items=[]
for u,t in sorted(pairs):
 digits=[u//192**j%192 for j in range(5)]
 items.append('  (!['+', '.join(map(str,digits))+'], '+tree(t)+')')
body+=',\n'.join(items)+''']

/-- All 479 terminal sub-boxes satisfy the exact radius test of their respective original owner. -/
theorem verified : cases.all (fun p => check test p.2 1 p.1) = true := by decide +kernel

/-- Every point of any recorded parent lies in a checked sub-box with an actual graph label. -/
theorem covered (p : Ticks × Tree) (hp : p ∈ cases) (v : Fin 5 → ℝ) (hv : Inside 1 p.1 v) :
    ∃ s k i, Inside s k v ∧ accepts s
      (defect (offsets s (Fin.cases 0 k) (label i).center)) (label i).radius = true := by
  have ok := List.all_eq_true.mp verified p hp
  exact covers p.2 _ 1 p.1 v hv (check_sound p.2 test 1 p.1 ok)

#print axioms covered
run_cmd do
  for ax in ← Lean.collectAxioms ``covered do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.Seed0RefinedCover
'''
(v/'Seed0RefinedCover.lean').write_text(body)
