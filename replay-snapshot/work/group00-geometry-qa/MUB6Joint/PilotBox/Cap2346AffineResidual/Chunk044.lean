import MUB6Joint.PilotBox.Cap2346AffineResidual.Split044.Node20403
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split044.Node20538
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split044.Node20583
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split044.Node20708
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split044.Node20844
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split044.Node20963
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split044.Node21042
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split044.Node21073
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split044.Node21121
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split044.Node21176
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split044.Node21333
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split044.Node21378
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split044.Node21387
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

private theorem join_affine044 (b : Box) (j : Fin 4) (l r : Tree) {bl br : Box}
    (cl : check capTest bl l = true) (cr : check capTest br r = true)
    (hl : left b j (midpoint b j) = bl) (hr : right b j (midpoint b j) = br) :
    check capTest b (.branch j l r) = true := by
  change (check capTest (left b j (midpoint b j)) l &&
    check capTest (right b j (midpoint b j)) r) = true
  rw [hl, hr]
  exact Bool.and_eq_true_iff.mpr ⟨cl,cr⟩

private def treeAffine20402 : Tree := .branch 3 treeAffine20403 treeAffine20538

private theorem checkAffine20402 : check capTest (![⟨-2147483648, -1073741824⟩, ⟨-2147483648, -1073741824⟩, ⟨-4294967296, -3221225472⟩, ⟨0, 2147483648⟩] : Box) treeAffine20402 = true := by
  exact join_affine044 _ 3 treeAffine20403 treeAffine20538 checkAffine20403 checkAffine20538
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine20401 : Tree := .branch 2 treeAffine20402 treeAffine20583

private theorem checkAffine20401 : check capTest (![⟨-2147483648, -1073741824⟩, ⟨-2147483648, -1073741824⟩, ⟨-4294967296, -2147483648⟩, ⟨0, 2147483648⟩] : Box) treeAffine20401 = true := by
  exact join_affine044 _ 2 treeAffine20402 treeAffine20583 checkAffine20402 checkAffine20583
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine20843 : Tree := .branch 0 treeAffine20844 treeAffine20963

private theorem checkAffine20843 : check capTest (![⟨-2147483648, -1610612736⟩, ⟨-536870912, 0⟩, ⟨-4294967296, -3758096384⟩, ⟨0, 536870912⟩] : Box) treeAffine20843 = true := by
  exact join_affine044 _ 0 treeAffine20844 treeAffine20963 checkAffine20844 checkAffine20963
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine20842 : Tree := .branch 3 treeAffine20843 treeAffine21042

private theorem checkAffine20842 : check capTest (![⟨-2147483648, -1610612736⟩, ⟨-536870912, 0⟩, ⟨-4294967296, -3758096384⟩, ⟨0, 1073741824⟩] : Box) treeAffine20842 = true := by
  exact join_affine044 _ 3 treeAffine20843 treeAffine21042 checkAffine20843 checkAffine21042
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine20841 : Tree := .branch 2 treeAffine20842 treeAffine21073

private theorem checkAffine20841 : check capTest (![⟨-2147483648, -1610612736⟩, ⟨-536870912, 0⟩, ⟨-4294967296, -3221225472⟩, ⟨0, 1073741824⟩] : Box) treeAffine20841 = true := by
  exact join_affine044 _ 2 treeAffine20842 treeAffine21073 checkAffine20842 checkAffine21073
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine20707 : Tree := .branch 1 treeAffine20708 treeAffine20841

private theorem checkAffine20707 : check capTest (![⟨-2147483648, -1610612736⟩, ⟨-1073741824, 0⟩, ⟨-4294967296, -3221225472⟩, ⟨0, 1073741824⟩] : Box) treeAffine20707 = true := by
  exact join_affine044 _ 1 treeAffine20708 treeAffine20841 checkAffine20708 checkAffine20841
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine21120 : Tree := .branch 1 treeAffine21121 treeAffine21176

private theorem checkAffine21120 : check capTest (![⟨-1610612736, -1073741824⟩, ⟨-1073741824, 0⟩, ⟨-4294967296, -3221225472⟩, ⟨0, 1073741824⟩] : Box) treeAffine21120 = true := by
  exact join_affine044 _ 1 treeAffine21121 treeAffine21176 checkAffine21121 checkAffine21176
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine20706 : Tree := .branch 0 treeAffine20707 treeAffine21120

private theorem checkAffine20706 : check capTest (![⟨-2147483648, -1073741824⟩, ⟨-1073741824, 0⟩, ⟨-4294967296, -3221225472⟩, ⟨0, 1073741824⟩] : Box) treeAffine20706 = true := by
  exact join_affine044 _ 0 treeAffine20707 treeAffine21120 checkAffine20707 checkAffine21120
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine20705 : Tree := .branch 3 treeAffine20706 treeAffine21333

private theorem checkAffine20705 : check capTest (![⟨-2147483648, -1073741824⟩, ⟨-1073741824, 0⟩, ⟨-4294967296, -3221225472⟩, ⟨0, 2147483648⟩] : Box) treeAffine20705 = true := by
  exact join_affine044 _ 3 treeAffine20706 treeAffine21333 checkAffine20706 checkAffine21333
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine20704 : Tree := .branch 2 treeAffine20705 treeAffine21378

private theorem checkAffine20704 : check capTest (![⟨-2147483648, -1073741824⟩, ⟨-1073741824, 0⟩, ⟨-4294967296, -2147483648⟩, ⟨0, 2147483648⟩] : Box) treeAffine20704 = true := by
  exact join_affine044 _ 2 treeAffine20705 treeAffine21378 checkAffine20705 checkAffine21378
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine20400 : Tree := .branch 1 treeAffine20401 treeAffine20704

private theorem checkAffine20400 : check capTest (![⟨-2147483648, -1073741824⟩, ⟨-2147483648, 0⟩, ⟨-4294967296, -2147483648⟩, ⟨0, 2147483648⟩] : Box) treeAffine20400 = true := by
  exact join_affine044 _ 1 treeAffine20401 treeAffine20704 checkAffine20401 checkAffine20704
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine20399 : Tree := .branch 0 treeAffine20400 treeAffine21387

private theorem checkAffine20399 : check capTest (![⟨-2147483648, 0⟩, ⟨-2147483648, 0⟩, ⟨-4294967296, -2147483648⟩, ⟨0, 2147483648⟩] : Box) treeAffine20399 = true := by
  exact join_affine044 _ 0 treeAffine20400 treeAffine21387 checkAffine20400 checkAffine21387
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- The closed input box of the original subtree at byte offset 20399. -/
def box044 : Box := ![⟨-2147483648, 0⟩, ⟨-2147483648, 0⟩, ⟨-4294967296, -2147483648⟩, ⟨0, 2147483648⟩]

/-- The same original branch instructions, assembled from the verified children. -/
def tree044 : Tree := treeAffine20399

/-- The rebuilt finite proof uses all the original leaf tests in their original positions. -/
theorem check044 : check capTest box044 tree044 = true := checkAffine20399

#print axioms check044
run_cmd do
  for ax in ← Lean.collectAxioms ``check044 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
