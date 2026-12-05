import MUB6Joint.PilotBox.Cap2346AffineResidual.Split143.Node64416
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split143.Node64428
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split143.Node64479
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split143.Node64611
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split143.Node64649
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split143.Node64768
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split143.Node64914
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split143.Node64936
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split143.Node65039
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split143.Node65199
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split143.Node65290
import MUB6Joint.PilotBox.Cap2346AffineResidual.Split143.Node65419
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

private theorem join_affine143 (b : Box) (j : Fin 4) (l r : Tree) {bl br : Box}
    (cl : check capTest bl l = true) (cr : check capTest br r = true)
    (hl : left b j (midpoint b j) = bl) (hr : right b j (midpoint b j) = br) :
    check capTest b (.branch j l r) = true := by
  change (check capTest (left b j (midpoint b j)) l &&
    check capTest (right b j (midpoint b j)) r) = true
  rw [hl, hr]
  exact Bool.and_eq_true_iff.mpr ⟨cl,cr⟩

private def treeAffine64427 : Tree := .branch 2 treeAffine64428 treeAffine64479

private theorem checkAffine64427 : check capTest (![⟨0, 536870912⟩, ⟨2684354560, 3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine64427 = true := by
  exact join_affine143 _ 2 treeAffine64428 treeAffine64479 checkAffine64428 checkAffine64479
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine64415 : Tree := .branch 1 treeAffine64416 treeAffine64427

private theorem checkAffine64415 : check capTest (![⟨0, 536870912⟩, ⟨2147483648, 3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine64415 = true := by
  exact join_affine143 _ 1 treeAffine64416 treeAffine64427 checkAffine64416 checkAffine64427
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine64935 : Tree := .branch 2 treeAffine64936 treeAffine65039

private theorem checkAffine64935 : check capTest (![⟨805306368, 1073741824⟩, ⟨2952790016, 3221225472⟩, ⟨-1610612736, -1073741824⟩, ⟨2147483648, 2684354560⟩] : Box) treeAffine64935 = true := by
  exact join_affine143 _ 2 treeAffine64936 treeAffine65039 checkAffine64936 checkAffine65039
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine64913 : Tree := .branch 1 treeAffine64914 treeAffine64935

private theorem checkAffine64913 : check capTest (![⟨805306368, 1073741824⟩, ⟨2684354560, 3221225472⟩, ⟨-1610612736, -1073741824⟩, ⟨2147483648, 2684354560⟩] : Box) treeAffine64913 = true := by
  exact join_affine143 _ 1 treeAffine64914 treeAffine64935 checkAffine64914 checkAffine64935
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine64767 : Tree := .branch 0 treeAffine64768 treeAffine64913

private theorem checkAffine64767 : check capTest (![⟨536870912, 1073741824⟩, ⟨2684354560, 3221225472⟩, ⟨-1610612736, -1073741824⟩, ⟨2147483648, 2684354560⟩] : Box) treeAffine64767 = true := by
  exact join_affine143 _ 0 treeAffine64768 treeAffine64913 checkAffine64768 checkAffine64913
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine65198 : Tree := .branch 0 treeAffine65199 treeAffine65290

private theorem checkAffine65198 : check capTest (![⟨536870912, 1073741824⟩, ⟨2684354560, 3221225472⟩, ⟨-1610612736, -1073741824⟩, ⟨2684354560, 3221225472⟩] : Box) treeAffine65198 = true := by
  exact join_affine143 _ 0 treeAffine65199 treeAffine65290 checkAffine65199 checkAffine65290
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine64766 : Tree := .branch 3 treeAffine64767 treeAffine65198

private theorem checkAffine64766 : check capTest (![⟨536870912, 1073741824⟩, ⟨2684354560, 3221225472⟩, ⟨-1610612736, -1073741824⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine64766 = true := by
  exact join_affine143 _ 3 treeAffine64767 treeAffine65198 checkAffine64767 checkAffine65198
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine64648 : Tree := .branch 2 treeAffine64649 treeAffine64766

private theorem checkAffine64648 : check capTest (![⟨536870912, 1073741824⟩, ⟨2684354560, 3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine64648 = true := by
  exact join_affine143 _ 2 treeAffine64649 treeAffine64766 checkAffine64649 checkAffine64766
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine64610 : Tree := .branch 1 treeAffine64611 treeAffine64648

private theorem checkAffine64610 : check capTest (![⟨536870912, 1073741824⟩, ⟨2147483648, 3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine64610 = true := by
  exact join_affine143 _ 1 treeAffine64611 treeAffine64648 checkAffine64611 checkAffine64648
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine64414 : Tree := .branch 0 treeAffine64415 treeAffine64610

private theorem checkAffine64414 : check capTest (![⟨0, 1073741824⟩, ⟨2147483648, 3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine64414 = true := by
  exact join_affine143 _ 0 treeAffine64415 treeAffine64610 checkAffine64415 checkAffine64610
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

private def treeAffine64413 : Tree := .branch 3 treeAffine64414 treeAffine65419

private theorem checkAffine64413 : check capTest (![⟨0, 1073741824⟩, ⟨2147483648, 3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨2147483648, 4294967296⟩] : Box) treeAffine64413 = true := by
  exact join_affine143 _ 3 treeAffine64414 treeAffine65419 checkAffine64414 checkAffine65419
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- The closed input box of the original subtree at byte offset 64413. -/
def box143 : Box := ![⟨0, 1073741824⟩, ⟨2147483648, 3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨2147483648, 4294967296⟩]

/-- The same original branch instructions, assembled from the verified children. -/
def tree143 : Tree := treeAffine64413

/-- The rebuilt finite proof uses all the original leaf tests in their original positions. -/
theorem check143 : check capTest box143 tree143 = true := checkAffine64413

#print axioms check143
run_cmd do
  for ax in ← Lean.collectAxioms ``check143 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
