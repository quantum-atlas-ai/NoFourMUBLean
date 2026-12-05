import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node9311
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node9329
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node9347
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node9484
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node9639
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node9678
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node9806
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node9812
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node9987
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node10104
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node10243
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node10286
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node10339
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node10406
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split018.Node10425
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

private theorem join_affine018 (b : Box) (j : Fin 4) (l r : Tree) {bl br : Box}
    (cl : check capTest bl l = true) (cr : check capTest br r = true)
    (hl : left b j (midpoint b j) = bl) (hr : right b j (midpoint b j) = br) :
    check capTest b (.branch j l r) = true := by
  change (check capTest (left b j (midpoint b j)) l &&
    check capTest (right b j (midpoint b j)) r) = true
  rw [hl, hr]
  exact Bool.and_eq_true_iff.mpr ⟨cl,cr⟩

private def treeAffine9346 : Tree := .branch 1 treeAffine9347 treeAffine9484

private theorem checkAffine9346 : check capTest (![⟨-3758096384, -3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨-2147483648, -1073741824⟩, ⟨1073741824, 2147483648⟩] : Box) treeAffine9346 = true := by
  exact join_affine018 _ 1 treeAffine9347 treeAffine9484 checkAffine9347 checkAffine9484
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine9328 : Tree := .branch 0 treeAffine9329 treeAffine9346

private theorem checkAffine9328 : check capTest (![⟨-4294967296, -3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨-2147483648, -1073741824⟩, ⟨1073741824, 2147483648⟩] : Box) treeAffine9328 = true := by
  exact join_affine018 _ 0 treeAffine9329 treeAffine9346 checkAffine9329 checkAffine9346
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine9310 : Tree := .branch 3 treeAffine9311 treeAffine9328

private theorem checkAffine9310 : check capTest (![⟨-4294967296, -3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨-2147483648, -1073741824⟩, ⟨0, 2147483648⟩] : Box) treeAffine9310 = true := by
  exact join_affine018 _ 3 treeAffine9311 treeAffine9328 checkAffine9311 checkAffine9328
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine9309 : Tree := .branch 2 treeAffine9310 treeAffine9639

private theorem checkAffine9309 : check capTest (![⟨-4294967296, -3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩] : Box) treeAffine9309 = true := by
  exact join_affine018 _ 2 treeAffine9310 treeAffine9639 checkAffine9310 checkAffine9639
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine9308 : Tree := .branch 1 treeAffine9309 treeAffine9678

private theorem checkAffine9308 : check capTest (![⟨-4294967296, -3221225472⟩, ⟨-2147483648, 0⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩] : Box) treeAffine9308 = true := by
  exact join_affine018 _ 1 treeAffine9309 treeAffine9678 checkAffine9309 checkAffine9678
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine9811 : Tree := .branch 0 treeAffine9812 treeAffine9987

private theorem checkAffine9811 : check capTest (![⟨-3221225472, -2684354560⟩, ⟨-2147483648, -1610612736⟩, ⟨-2147483648, -1610612736⟩, ⟨1073741824, 1610612736⟩] : Box) treeAffine9811 = true := by
  exact join_affine018 _ 0 treeAffine9812 treeAffine9987 checkAffine9812 checkAffine9987
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine9810 : Tree := .branch 3 treeAffine9811 treeAffine10104

private theorem checkAffine9810 : check capTest (![⟨-3221225472, -2684354560⟩, ⟨-2147483648, -1610612736⟩, ⟨-2147483648, -1610612736⟩, ⟨1073741824, 2147483648⟩] : Box) treeAffine9810 = true := by
  exact join_affine018 _ 3 treeAffine9811 treeAffine10104 checkAffine9811 checkAffine10104
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine9809 : Tree := .branch 2 treeAffine9810 treeAffine10243

private theorem checkAffine9809 : check capTest (![⟨-3221225472, -2684354560⟩, ⟨-2147483648, -1610612736⟩, ⟨-2147483648, -1073741824⟩, ⟨1073741824, 2147483648⟩] : Box) treeAffine9809 = true := by
  exact join_affine018 _ 2 treeAffine9810 treeAffine10243 checkAffine9810 checkAffine10243
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine9808 : Tree := .branch 1 treeAffine9809 treeAffine10286

private theorem checkAffine9808 : check capTest (![⟨-3221225472, -2684354560⟩, ⟨-2147483648, -1073741824⟩, ⟨-2147483648, -1073741824⟩, ⟨1073741824, 2147483648⟩] : Box) treeAffine9808 = true := by
  exact join_affine018 _ 1 treeAffine9809 treeAffine10286 checkAffine9809 checkAffine10286
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine9807 : Tree := .branch 0 treeAffine9808 treeAffine10339

private theorem checkAffine9807 : check capTest (![⟨-3221225472, -2147483648⟩, ⟨-2147483648, -1073741824⟩, ⟨-2147483648, -1073741824⟩, ⟨1073741824, 2147483648⟩] : Box) treeAffine9807 = true := by
  exact join_affine018 _ 0 treeAffine9808 treeAffine10339 checkAffine9808 checkAffine10339
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine9805 : Tree := .branch 3 treeAffine9806 treeAffine9807

private theorem checkAffine9805 : check capTest (![⟨-3221225472, -2147483648⟩, ⟨-2147483648, -1073741824⟩, ⟨-2147483648, -1073741824⟩, ⟨0, 2147483648⟩] : Box) treeAffine9805 = true := by
  exact join_affine018 _ 3 treeAffine9806 treeAffine9807 checkAffine9806 checkAffine9807
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine9804 : Tree := .branch 2 treeAffine9805 treeAffine10406

private theorem checkAffine9804 : check capTest (![⟨-3221225472, -2147483648⟩, ⟨-2147483648, -1073741824⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩] : Box) treeAffine9804 = true := by
  exact join_affine018 _ 2 treeAffine9805 treeAffine10406 checkAffine9805 checkAffine10406
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine9803 : Tree := .branch 1 treeAffine9804 treeAffine10425

private theorem checkAffine9803 : check capTest (![⟨-3221225472, -2147483648⟩, ⟨-2147483648, 0⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩] : Box) treeAffine9803 = true := by
  exact join_affine018 _ 1 treeAffine9804 treeAffine10425 checkAffine9804 checkAffine10425
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine9307 : Tree := .branch 0 treeAffine9308 treeAffine9803

private theorem checkAffine9307 : check capTest (![⟨-4294967296, -2147483648⟩, ⟨-2147483648, 0⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩] : Box) treeAffine9307 = true := by
  exact join_affine018 _ 0 treeAffine9308 treeAffine9803 checkAffine9308 checkAffine9803
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- The closed input box of the original subtree at byte offset 9307. -/
def box018 : Box := ![⟨-4294967296, -2147483648⟩, ⟨-2147483648, 0⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩]

/-- The same original branch instructions, assembled from the verified children. -/
def tree018 : Tree := treeAffine9307

/-- The rebuilt finite proof uses all the original leaf tests in their original positions. -/
theorem check018 : check capTest box018 tree018 = true := checkAffine9307

#print axioms check018
run_cmd do
  for ax in ← Lean.collectAxioms ``check018 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
