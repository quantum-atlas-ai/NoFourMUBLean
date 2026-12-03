module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

/-- An actual complete complex orthonormal basis of the six-dimensional space. -/
abbrev Basis6 := OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6))

/-- Every overlap between vectors of the two bases has squared modulus one sixth. -/
def BasisUnbiased (a b : Basis6) : Prop :=
  ∀ i j, Complex.normSq (inner ℂ (a i) (b j)) = (1 / 6 : ℝ)

/-- All ordered pairs of distinct labels satisfy the full unbiasedness constraint. -/
def BasisMUBFamily {n : ℕ} (b : Fin n → Basis6) : Prop :=
  ∀ r s, r ≠ s → BasisUnbiased (b r) (b s)

/-- The immutable research endpoint, stated on complete bases rather than a
restricted matrix family: three exist and four cannot exist. This is only a
proposition definition; no nonexistence or existence proof is asserted. -/
def MUB6CompleteClaim : Prop :=
  (∃ b : Fin 3 → Basis6, BasisMUBFamily b) ∧
    ¬ ∃ b : Fin 4 → Basis6, BasisMUBFamily b

end QatlibDev.OpenQuestions.MUB6
