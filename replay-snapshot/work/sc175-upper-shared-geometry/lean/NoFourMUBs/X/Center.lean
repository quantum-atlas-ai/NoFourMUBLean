import NoFourMUBs.Horizontal

open Matrix Hadamard6

namespace NoFourMUBs.X

/-- `I6 → ℕ` in the order `inl 0, inl 1, inl 2, inr 0, inr 1, inr 2`. -/
def fidx : I6 → ℕ
  | .inl i => i.val
  | .inr i => i.val + 3

/-- `F6`'s phase matrix: `PF_{ji} = 2π (j i mod 6)/6`. -/
noncomputable def PF : RMat6 := fun j i => 2 * Real.pi * ((fidx j * fidx i % 6 : ℕ) : ℝ) / 6

end NoFourMUBs.X
