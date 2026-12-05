module

public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The source's fifteen unordered row pairs and thirty real outputs
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian

abbrev I6 := Fin 6
abbrev P := Fin 15
def rows : P → I6 × I6 := ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
def rowIndex (i : Fin 30) : P := ⟨i.val%15,Nat.mod_lt _ (by decide)⟩
def isImag (i : Fin 30) : Bool := if i.val < (15:ℕ) then false else true

theorem different_rows (p : P) : (rows p).1 ≠ (rows p).2 := by
  have h : ∀ t, (rows t).1 ≠ (rows t).2 := by decide +kernel
  exact h p

end QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian
