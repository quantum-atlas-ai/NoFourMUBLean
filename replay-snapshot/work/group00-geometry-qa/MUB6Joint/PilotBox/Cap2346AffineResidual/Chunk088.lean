import MUB6Joint.PilotBox.Cap2346AffineResidual.Split088.Node41375
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split088.Node41552
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split088.Node41578
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split088.Node41661
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split088.Node41771
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split088.Node41868
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split088.Node41995
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split088.Node41997
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split088.Node42035
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split088.Node42154
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split088.Node42258
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split088.Node42377
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split088.Node42456
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

private theorem join_affine088 (b : Box) (j : Fin 4) (l r : Tree) {bl br : Box}
    (cl : check capTest bl l = true) (cr : check capTest br r = true)
    (hl : left b j (midpoint b j) = bl) (hr : right b j (midpoint b j) = br) :
    check capTest b (.branch j l r) = true := by
  change (check capTest (left b j (midpoint b j)) l &&
    check capTest (right b j (midpoint b j)) r) = true
  rw [hl, hr]
  exact Bool.and_eq_true_iff.mpr ⟨cl,cr⟩

private def treeAffine41577 : Tree := .branch 1 treeAffine41578 treeAffine41661

private theorem checkAffine41577 : check capTest (![⟨-2684354560, -2415919104⟩, ⟨0, 536870912⟩, ⟨536870912, 1073741824⟩, ⟨3221225472, 3758096384⟩] : Box) treeAffine41577 = true := by
  exact join_affine088 _ 1 treeAffine41578 treeAffine41661 checkAffine41578 checkAffine41661
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine41770 : Tree := .branch 1 treeAffine41771 treeAffine41868

private theorem checkAffine41770 : check capTest (![⟨-2415919104, -2147483648⟩, ⟨0, 536870912⟩, ⟨536870912, 1073741824⟩, ⟨3221225472, 3758096384⟩] : Box) treeAffine41770 = true := by
  exact join_affine088 _ 1 treeAffine41771 treeAffine41868 checkAffine41771 checkAffine41868
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine41576 : Tree := .branch 0 treeAffine41577 treeAffine41770

private theorem checkAffine41576 : check capTest (![⟨-2684354560, -2147483648⟩, ⟨0, 536870912⟩, ⟨536870912, 1073741824⟩, ⟨3221225472, 3758096384⟩] : Box) treeAffine41576 = true := by
  exact join_affine088 _ 0 treeAffine41577 treeAffine41770 checkAffine41577 checkAffine41770
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine41575 : Tree := .branch 3 treeAffine41576 treeAffine41995

private theorem checkAffine41575 : check capTest (![⟨-2684354560, -2147483648⟩, ⟨0, 536870912⟩, ⟨536870912, 1073741824⟩, ⟨3221225472, 4294967296⟩] : Box) treeAffine41575 = true := by
  exact join_affine088 _ 3 treeAffine41576 treeAffine41995 checkAffine41576 checkAffine41995
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine41551 : Tree := .branch 2 treeAffine41552 treeAffine41575

private theorem checkAffine41551 : check capTest (![⟨-2684354560, -2147483648⟩, ⟨0, 536870912⟩, ⟨0, 1073741824⟩, ⟨3221225472, 4294967296⟩] : Box) treeAffine41551 = true := by
  exact join_affine088 _ 2 treeAffine41552 treeAffine41575 checkAffine41552 checkAffine41575
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine42034 : Tree := .branch 1 treeAffine42035 treeAffine42154

private theorem checkAffine42034 : check capTest (![⟨-2684354560, -2415919104⟩, ⟨536870912, 1073741824⟩, ⟨536870912, 1073741824⟩, ⟨3221225472, 3758096384⟩] : Box) treeAffine42034 = true := by
  exact join_affine088 _ 1 treeAffine42035 treeAffine42154 checkAffine42035 checkAffine42154
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine42257 : Tree := .branch 1 treeAffine42258 treeAffine42377

private theorem checkAffine42257 : check capTest (![⟨-2415919104, -2147483648⟩, ⟨536870912, 1073741824⟩, ⟨536870912, 1073741824⟩, ⟨3221225472, 3758096384⟩] : Box) treeAffine42257 = true := by
  exact join_affine088 _ 1 treeAffine42258 treeAffine42377 checkAffine42258 checkAffine42377
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine42033 : Tree := .branch 0 treeAffine42034 treeAffine42257

private theorem checkAffine42033 : check capTest (![⟨-2684354560, -2147483648⟩, ⟨536870912, 1073741824⟩, ⟨536870912, 1073741824⟩, ⟨3221225472, 3758096384⟩] : Box) treeAffine42033 = true := by
  exact join_affine088 _ 0 treeAffine42034 treeAffine42257 checkAffine42034 checkAffine42257
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine42032 : Tree := .branch 3 treeAffine42033 treeAffine42456

private theorem checkAffine42032 : check capTest (![⟨-2684354560, -2147483648⟩, ⟨536870912, 1073741824⟩, ⟨536870912, 1073741824⟩, ⟨3221225472, 4294967296⟩] : Box) treeAffine42032 = true := by
  exact join_affine088 _ 3 treeAffine42033 treeAffine42456 checkAffine42033 checkAffine42456
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine41996 : Tree := .branch 2 treeAffine41997 treeAffine42032

private theorem checkAffine41996 : check capTest (![⟨-2684354560, -2147483648⟩, ⟨536870912, 1073741824⟩, ⟨0, 1073741824⟩, ⟨3221225472, 4294967296⟩] : Box) treeAffine41996 = true := by
  exact join_affine088 _ 2 treeAffine41997 treeAffine42032 checkAffine41997 checkAffine42032
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine41550 : Tree := .branch 1 treeAffine41551 treeAffine41996

private theorem checkAffine41550 : check capTest (![⟨-2684354560, -2147483648⟩, ⟨0, 1073741824⟩, ⟨0, 1073741824⟩, ⟨3221225472, 4294967296⟩] : Box) treeAffine41550 = true := by
  exact join_affine088 _ 1 treeAffine41551 treeAffine41996 checkAffine41551 checkAffine41996
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine41374 : Tree := .branch 0 treeAffine41375 treeAffine41550

private theorem checkAffine41374 : check capTest (![⟨-3221225472, -2147483648⟩, ⟨0, 1073741824⟩, ⟨0, 1073741824⟩, ⟨3221225472, 4294967296⟩] : Box) treeAffine41374 = true := by
  exact join_affine088 _ 0 treeAffine41375 treeAffine41550 checkAffine41375 checkAffine41550
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- The closed input box of the original subtree at byte offset 41374. -/
def box088 : Box := ![⟨-3221225472, -2147483648⟩, ⟨0, 1073741824⟩, ⟨0, 1073741824⟩, ⟨3221225472, 4294967296⟩]

/-- The same original branch instructions, assembled from the verified children. -/
def tree088 : Tree := treeAffine41374

/-- The rebuilt finite proof uses all the original leaf tests in their original positions. -/
theorem check088 : check capTest box088 tree088 = true := checkAffine41374

#print axioms check088
run_cmd do
  for ax in ← Lean.collectAxioms ``check088 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
