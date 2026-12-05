import Init.Data.List.Nat.TakeDrop
import Init.Data.List.OfFn
import Init.Data.Array.Lemmas
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.IntegerSpectralLists

/-- Compute an integer row product by a single pass over the certificate rows. -/
def dot (a b : Array Int) : Int := (List.zipWith (· * ·) a.toList b.toList).sum

/-- The single-pass dot product agrees with the indexed row product. -/
theorem dot_eq {n : Nat} (a b : Array Int) (ha : a.size = n) (hb : b.size = n) :
    dot a b = (List.ofFn fun k : Fin n => a[k.val]?.getD 0 * b[k.val]?.getD 0).sum := by
  unfold dot
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [ha, hb]
  · intro k left right
    have ka : k < a.size := ha.symm ▸ (by simpa using right : k < n)
    have kb : k < b.size := hb.symm ▸ (by simpa using right : k < n)
    simp only [List.getElem_zipWith, List.getElem_ofFn, Array.getElem_toList,
      getElem?_pos a k ka, getElem?_pos b k kb, Option.getD_some]

/-- Summing the squared widths in one pass agrees with the indexed norm formula. -/
theorem squares_eq {n : Nat} (a : Array Int) (ha : a.size = n) :
    (a.toList.map fun x => x^2).sum = (List.ofFn fun k : Fin n => (a[k.val]?.getD 0)^2).sum := by
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [ha]
  · intro k left right
    have ka : k < a.size := ha.symm ▸ (by simpa using right : k < n)
    simp only [List.getElem_map, List.getElem_ofFn, Array.getElem_toList,
      getElem?_pos a k ka, Option.getD_some]

end MUB6Joint.PilotBox.IntegerSpectralLists
