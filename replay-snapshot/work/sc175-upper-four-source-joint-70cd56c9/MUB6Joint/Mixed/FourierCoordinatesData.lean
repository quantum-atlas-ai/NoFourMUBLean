import MUB6Joint.FourierEnclosureGeometry
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedReuse

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.TangentGram (Frame)

abbrev ix : I6 ≃ Fin 6 := finSumFinEquiv

/-- The released rational phase center in the original six-dimensional matrix indices. -/
noncomputable def center (s : Witness) : RMat6 := fun i j => (s.phases (ix i) (ix j):ℝ)
/-- The released four real tangent directions in original matrix indices. -/
noncomputable def dirs (s : Witness) (k : Fin 4) : RMat6 :=
  fun i j => (s.frame.u (ix i) (ix j) k:ℝ)/s.frame.den
/-- The stored permutation in the six-dimensional complex matrix indices. -/
def perm (p : Equiv.Perm (Fin 6)) : Equiv.Perm I6 := (ix.trans p).trans ix.symm
/-- The stored winding in the convention of the physical chart. -/
def winds (s : Witness) : Matrix I6 I6 ℤ := fun i j => -s.wind (ix i) (ix j)

/-- A phase matrix already satisfying the horizontal gauge is fixed by the projection. -/
theorem hor_fixed {Y : RMat6} (hY : IsHorizontal Y) : hor Y = Y := by
  have hr : ∀ i, rowMean Y i = 0 := fun i => by simp [rowMean, hY.1 i]
  have hc : ∀ j, colMean Y j = 0 := fun j => by simp [colMean, hY.2 j]
  have ha : allMean Y = 0 := by rw [allMean_eq_rowMean]; simp [hr]
  ext i j
  simp [hor_apply, hr, hc, ha]

end MUB6Joint.MixedFourier
