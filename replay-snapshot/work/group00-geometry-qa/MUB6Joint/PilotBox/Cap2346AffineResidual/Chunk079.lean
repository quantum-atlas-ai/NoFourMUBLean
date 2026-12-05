import MUB6Joint.PilotBox.Cap2346AffineResidual.Split079.Node36745
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split079.Node36884
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split079.Node36999
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split079.Node37015
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split079.Node37064
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split079.Node37235
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split079.Node37260
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split079.Node37371
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split079.Node37442
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split079.Node37469
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split079.Node37632
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

private theorem join_affine079 (b : Box) (j : Fin 4) (l r : Tree) {bl br : Box}
    (cl : check capTest bl l = true) (cr : check capTest br r = true)
    (hl : left b j (midpoint b j) = bl) (hr : right b j (midpoint b j) = br) :
    check capTest b (.branch j l r) = true := by
  change (check capTest (left b j (midpoint b j)) l &&
    check capTest (right b j (midpoint b j)) r) = true
  rw [hl, hr]
  exact Bool.and_eq_true_iff.mpr ⟨cl,cr⟩

private def treeAffine36744 : Tree := .branch 0 treeAffine36745 treeAffine36884

private theorem checkAffine36744 : check capTest (![⟨-2147483648, -1073741824⟩, ⟨2147483648, 3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine36744 = true := by
  exact join_affine079 _ 0 treeAffine36745 treeAffine36884 checkAffine36745 checkAffine36884
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine36743 : Tree := .branch 3 treeAffine36744 treeAffine36999

private theorem checkAffine36743 : check capTest (![⟨-2147483648, -1073741824⟩, ⟨2147483648, 3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨2147483648, 4294967296⟩] : Box) treeAffine36743 = true := by
  exact join_affine079 _ 3 treeAffine36744 treeAffine36999 checkAffine36744 checkAffine36999
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine37063 : Tree := .branch 3 treeAffine37064 treeAffine37235

private theorem checkAffine37063 : check capTest (![⟨-2147483648, -1610612736⟩, ⟨2684354560, 3221225472⟩, ⟨-1073741824, -536870912⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine37063 = true := by
  exact join_affine079 _ 3 treeAffine37064 treeAffine37235 checkAffine37064 checkAffine37235
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine37259 : Tree := .branch 0 treeAffine37260 treeAffine37371

private theorem checkAffine37259 : check capTest (![⟨-2147483648, -1610612736⟩, ⟨2684354560, 3221225472⟩, ⟨-536870912, 0⟩, ⟨2147483648, 2684354560⟩] : Box) treeAffine37259 = true := by
  exact join_affine079 _ 0 treeAffine37260 treeAffine37371 checkAffine37260 checkAffine37371
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine37258 : Tree := .branch 3 treeAffine37259 treeAffine37442

private theorem checkAffine37258 : check capTest (![⟨-2147483648, -1610612736⟩, ⟨2684354560, 3221225472⟩, ⟨-536870912, 0⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine37258 = true := by
  exact join_affine079 _ 3 treeAffine37259 treeAffine37442 checkAffine37259 checkAffine37442
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine37062 : Tree := .branch 2 treeAffine37063 treeAffine37258

private theorem checkAffine37062 : check capTest (![⟨-2147483648, -1610612736⟩, ⟨2684354560, 3221225472⟩, ⟨-1073741824, 0⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine37062 = true := by
  exact join_affine079 _ 2 treeAffine37063 treeAffine37258 checkAffine37063 checkAffine37258
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine37014 : Tree := .branch 1 treeAffine37015 treeAffine37062

private theorem checkAffine37014 : check capTest (![⟨-2147483648, -1610612736⟩, ⟨2147483648, 3221225472⟩, ⟨-1073741824, 0⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine37014 = true := by
  exact join_affine079 _ 1 treeAffine37015 treeAffine37062 checkAffine37015 checkAffine37062
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine37013 : Tree := .branch 0 treeAffine37014 treeAffine37469

private theorem checkAffine37013 : check capTest (![⟨-2147483648, -1073741824⟩, ⟨2147483648, 3221225472⟩, ⟨-1073741824, 0⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine37013 = true := by
  exact join_affine079 _ 0 treeAffine37014 treeAffine37469 checkAffine37014 checkAffine37469
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine37012 : Tree := .branch 3 treeAffine37013 treeAffine37632

private theorem checkAffine37012 : check capTest (![⟨-2147483648, -1073741824⟩, ⟨2147483648, 3221225472⟩, ⟨-1073741824, 0⟩, ⟨2147483648, 4294967296⟩] : Box) treeAffine37012 = true := by
  exact join_affine079 _ 3 treeAffine37013 treeAffine37632 checkAffine37013 checkAffine37632
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine36742 : Tree := .branch 2 treeAffine36743 treeAffine37012

private theorem checkAffine36742 : check capTest (![⟨-2147483648, -1073741824⟩, ⟨2147483648, 3221225472⟩, ⟨-2147483648, 0⟩, ⟨2147483648, 4294967296⟩] : Box) treeAffine36742 = true := by
  exact join_affine079 _ 2 treeAffine36743 treeAffine37012 checkAffine36743 checkAffine37012
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- The closed input box of the original subtree at byte offset 36742. -/
def box079 : Box := ![⟨-2147483648, -1073741824⟩, ⟨2147483648, 3221225472⟩, ⟨-2147483648, 0⟩, ⟨2147483648, 4294967296⟩]

/-- The same original branch instructions, assembled from the verified children. -/
def tree079 : Tree := treeAffine36742

/-- The rebuilt finite proof uses all the original leaf tests in their original positions. -/
theorem check079 : check capTest box079 tree079 = true := checkAffine36742

#print axioms check079
run_cmd do
  for ax in ← Lean.collectAxioms ``check079 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
