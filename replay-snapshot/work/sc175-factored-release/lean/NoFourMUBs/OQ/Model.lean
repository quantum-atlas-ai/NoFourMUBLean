import NoFourMUBs.Basic

/-! The published matrix model, written out in the index type used by the OQ bridge. -/

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix

namespace NoFourMUBs.OQ

/-- Four pairwise unbiased unitary column matrices in the two three-element blocks. -/
def FourMatrixBases : Prop :=
  ∃ U : Fin 4 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ,
    (∀ k, U k * (U k)ᴴ = 1 ∧ (U k)ᴴ * U k = 1) ∧
    ∀ k l, k ≠ l → ∀ i j, Complex.normSq (((U k)ᴴ * U l) i j) = 1 / 6

/-- The upstream and expanded statements quantify over the same four bases. -/
theorem fourMUBs_iff_fourMatrixBases : FourMUBs ↔ FourMatrixBases := Iff.rfl

end NoFourMUBs.OQ
