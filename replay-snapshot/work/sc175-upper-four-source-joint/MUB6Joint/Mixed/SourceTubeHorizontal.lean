import MUB6Joint.Mixed.FourierCoordinatesData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 64000
namespace MUB6Joint.MixedFourier.SourceTube
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6 QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.TangentGram (Frame)

/-- Horizontal projection commutes with row and column permutations. -/
theorem reorder_hor (s t : Equiv.Perm I6) (Y : RMat6) :
    hor (Y.submatrix s t) = (hor Y).submatrix s t := by
  ext i j
  simp only [hor, Matrix.of_apply, Matrix.submatrix_apply, rowMean, colMean, allMean]
  rw [Equiv.sum_comp t (Y (s i)), Equiv.sum_comp s (fun a => Y a (t j)), FourierEnclosureGeometry.sum_reindex s t Y]

/-- Permuting the two axes preserves the Frobenius norm. -/
theorem reorder_norm (s t : Equiv.Perm I6) (Y : RMat6) : frob (Y.submatrix s t) = frob Y := by
  rw [frob_eq_sqrt, frob_eq_sqrt]
  exact congrArg Real.sqrt (FourierEnclosureGeometry.sum_reindex s t (fun i j => (Y i j)^2))


/-- The horizontal displacement measured at the chosen Fourier lift, still in the original row order. -/
noncomputable def delta0 (s : Witness) (Q : RMat6) (N : Matrix I6 I6 ℤ) : RMat6 :=
  hor (Q-X.PF.submatrix (perm s.rows) (perm s.cols)+wind (winds s-N))

theorem raw_bound (s : Witness) (Q A : RMat6) (D : Fin 4 → RMat6) (N : Matrix I6 I6 ℤ)
    (w : Fin 4 → ℝ) (b c n : ℝ)
    (hC : frob (hor (A-X.PF.submatrix (perm s.rows) (perm s.cols)+wind (winds s))) ≤ b)
    (hD : frob (hor (tang D w)) ≤ c)
    (hN : frob (Q-A-tang D w-wind N) ≤ n) : frob (delta0 s Q N) ≤ b+c+n := by
  let R := Q-A-tang D w-wind N
  let C := A-X.PF.submatrix (perm s.rows) (perm s.cols)+wind (winds s)
  have id : Q-X.PF.submatrix (perm s.rows) (perm s.cols)+wind (winds s-N) = (R+tang D w)+C := by
    ext i j
    simp only [R,C,wind,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Int.cast_sub]
    ring
  rw [delta0,id,hor_add,hor_add]
  have a := frob_add_le (hor R+hor (tang D w)) (hor C)
  have d := frob_add_le (hor R) (hor (tang D w))
  have r := (frob_hor_le R).trans hN
  change frob (hor C) ≤ b at hC
  linarith

theorem hor_scale (v : ℝ) (Z : RMat6) : hor (v • Z) = v • hor Z := by
  ext i j
  simp only [hor_apply,Matrix.smul_apply,smul_eq_mul,rowMean,colMean,allMean,← Finset.mul_sum]
  ring

theorem hor_sum {ι : Type*} (S : Finset ι) (z : ι → RMat6) :
    hor (∑ i ∈ S, z i) = ∑ i ∈ S, hor (z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext i j; simp [hor_apply,rowMean,colMean,allMean]
  | insert i S hi ih => simp only [Finset.sum_insert hi, hor_add, ih]

theorem norm_sum {ι : Type*} (S : Finset ι) (z : ι → RMat6) :
    frob (∑ i ∈ S, z i) ≤ ∑ i ∈ S, frob (z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [frob_eq_sqrt,sumsq]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (frob_add_le _ _).trans (add_le_add le_rfl ih)

theorem hor_diff (A B : RMat6) : hor (A-B) = hor A - hor B := by
  have h : hor (-B) = -hor B := by simpa only [neg_one_smul] using hor_scale (-1) B
  simp only [sub_eq_add_neg,hor_add,h]

end MUB6Joint.MixedFourier.SourceTube
