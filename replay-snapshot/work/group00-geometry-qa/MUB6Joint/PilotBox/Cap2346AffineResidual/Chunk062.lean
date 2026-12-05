import MUB6Joint.PilotBox.Cap2346AffineResidual.Split062.Node27321
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split062.Node27370
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split062.Node27529
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split062.Node27585
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split062.Node27745
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split062.Node27845
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split062.Node27927
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split062.Node27972
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split062.Node28127
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split062.Node28178
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

private theorem join_affine062 (b : Box) (j : Fin 4) (l r : Tree) {bl br : Box}
    (cl : check capTest bl l = true) (cr : check capTest br r = true)
    (hl : left b j (midpoint b j) = bl) (hr : right b j (midpoint b j) = br) :
    check capTest b (.branch j l r) = true := by
  change (check capTest (left b j (midpoint b j)) l &&
    check capTest (right b j (midpoint b j)) r) = true
  rw [hl, hr]
  exact Bool.and_eq_true_iff.mpr ⟨cl,cr⟩

private def treeAffine27320 : Tree := .branch 1 treeAffine27321 treeAffine27370

private theorem checkAffine27320 : check capTest (![⟨-4294967296, -3221225472⟩, ⟨0, 2147483648⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩] : Box) treeAffine27320 = true := by
  exact join_affine062 _ 1 treeAffine27321 treeAffine27370 checkAffine27321 checkAffine27370
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine27319 : Tree := .branch 0 treeAffine27320 treeAffine27529

private theorem checkAffine27319 : check capTest (![⟨-4294967296, -2147483648⟩, ⟨0, 2147483648⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩] : Box) treeAffine27319 = true := by
  exact join_affine062 _ 0 treeAffine27320 treeAffine27529 checkAffine27320 checkAffine27529
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine27926 : Tree := .branch 1 treeAffine27927 treeAffine27972

private theorem checkAffine27926 : check capTest (![⟨-3221225472, -2684354560⟩, ⟨1073741824, 2147483648⟩, ⟨-1073741824, 0⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine27926 = true := by
  exact join_affine062 _ 1 treeAffine27927 treeAffine27972 checkAffine27927 checkAffine27972
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine27925 : Tree := .branch 0 treeAffine27926 treeAffine28127

private theorem checkAffine27925 : check capTest (![⟨-3221225472, -2147483648⟩, ⟨1073741824, 2147483648⟩, ⟨-1073741824, 0⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine27925 = true := by
  exact join_affine062 _ 0 treeAffine27926 treeAffine28127 checkAffine27926 checkAffine28127
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine27924 : Tree := .branch 3 treeAffine27925 treeAffine28178

private theorem checkAffine27924 : check capTest (![⟨-3221225472, -2147483648⟩, ⟨1073741824, 2147483648⟩, ⟨-1073741824, 0⟩, ⟨2147483648, 4294967296⟩] : Box) treeAffine27924 = true := by
  exact join_affine062 _ 3 treeAffine27925 treeAffine28178 checkAffine27925 checkAffine28178
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine27844 : Tree := .branch 2 treeAffine27845 treeAffine27924

private theorem checkAffine27844 : check capTest (![⟨-3221225472, -2147483648⟩, ⟨1073741824, 2147483648⟩, ⟨-2147483648, 0⟩, ⟨2147483648, 4294967296⟩] : Box) treeAffine27844 = true := by
  exact join_affine062 _ 2 treeAffine27845 treeAffine27924 checkAffine27845 checkAffine27924
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine27744 : Tree := .branch 1 treeAffine27745 treeAffine27844

private theorem checkAffine27744 : check capTest (![⟨-3221225472, -2147483648⟩, ⟨0, 2147483648⟩, ⟨-2147483648, 0⟩, ⟨2147483648, 4294967296⟩] : Box) treeAffine27744 = true := by
  exact join_affine062 _ 1 treeAffine27745 treeAffine27844 checkAffine27745 checkAffine27844
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine27584 : Tree := .branch 0 treeAffine27585 treeAffine27744

private theorem checkAffine27584 : check capTest (![⟨-4294967296, -2147483648⟩, ⟨0, 2147483648⟩, ⟨-2147483648, 0⟩, ⟨2147483648, 4294967296⟩] : Box) treeAffine27584 = true := by
  exact join_affine062 _ 0 treeAffine27585 treeAffine27744 checkAffine27585 checkAffine27744
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine27318 : Tree := .branch 3 treeAffine27319 treeAffine27584

private theorem checkAffine27318 : check capTest (![⟨-4294967296, -2147483648⟩, ⟨0, 2147483648⟩, ⟨-2147483648, 0⟩, ⟨0, 4294967296⟩] : Box) treeAffine27318 = true := by
  exact join_affine062 _ 3 treeAffine27319 treeAffine27584 checkAffine27319 checkAffine27584
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- The closed input box of the original subtree at byte offset 27318. -/
def box062 : Box := ![⟨-4294967296, -2147483648⟩, ⟨0, 2147483648⟩, ⟨-2147483648, 0⟩, ⟨0, 4294967296⟩]

/-- The same original branch instructions, assembled from the verified children. -/
def tree062 : Tree := treeAffine27318

/-- The rebuilt finite proof uses all the original leaf tests in their original positions. -/
theorem check062 : check capTest box062 tree062 = true := checkAffine27318

#print axioms check062
run_cmd do
  for ax in ← Lean.collectAxioms ``check062 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
