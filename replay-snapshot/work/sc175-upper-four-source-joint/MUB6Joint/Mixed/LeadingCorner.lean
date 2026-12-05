import MUB6Joint.Mixed.CornerSides
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.SeedAtlas.Mixed.LeadingCorner
open Matrix Hadamard6 NoFourMUBs.Step2

/-- Permute only the three rows or columns in the leading seed. -/
def blockPerm (p : Equiv.Perm I3) : Equiv.Perm I6 := Equiv.sumCongr p (Equiv.refl I3)

private theorem block_left (p : Equiv.Perm I3) (i : I3) :
    blockPerm p (.inl i) = .inl (p i) := rfl

private theorem block_right (p : Equiv.Perm I3) (i : I3) :
    blockPerm p (.inr i) = .inr i := rfl

/-- Put the four seed phases into their usual positions in a real phase matrix. -/
def phaseSeed (θ : Fin 4 → ℝ) : RMat6 :=
  Matrix.fromBlocks (Matrix.of ![![0, 0, 0], ![0, θ 0, θ 1], ![0, θ 2, θ 3]]) 0 0 0

private theorem phase_seed_leading (θ : Fin 4 → ℝ) :
    leadingBlock (phaseMat (phaseSeed θ)) = seedCorner (seedOf θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leadingBlock, phaseMat, phaseSeed, seedCorner, corner, seedOf, Circle.coe_exp]

private theorem leading_gfun (k : Fin 4) {A B : Mat6} (h : leadingBlock A = leadingBlock B) :
    leadingBlock (gfun k A) = leadingBlock (gfun k B) := by
  ext i j
  fin_cases k
  · exact congrFun (congrFun h i) j
  · exact congrArg (fun z : ℂ => star z) (congrFun (congrFun h i) j)
  · exact congrFun (congrFun h j) i
  · exact congrArg (fun z : ℂ => star z) (congrFun (congrFun h j) i)

private theorem dephase_leading {A B : Mat6} (h : leadingBlock A = leadingBlock B)
    (r c : Equiv.Perm I3) :
    leadingBlock (dephase (A.submatrix (blockPerm r) (blockPerm c))) =
      leadingBlock (dephase (B.submatrix (blockPerm r) (blockPerm c))) := by
  have entry (i j : I3) : A (.inl i) (.inl j) = B (.inl i) (.inl j) :=
    congrFun (congrFun h i) j
  ext i j
  simp only [leadingBlock, dephase, phaseTransform, dephaseRowFactor, dephaseColumnFactor,
    Matrix.submatrix_apply, block_left, entry]

/-- The redephased leading seed depends only on the four original seed phases. -/
theorem read_corner {K : Mat6} {θ : Fin 4 → ℝ} (h : leadingBlock K = seedCorner (seedOf θ))
    (k : Fin 4) (r c : Equiv.Perm I3) :
    leadingBlock (cornerMat k (blockPerm r) (blockPerm c) K) =
      seedCorner (seedOf (cornerTheta (gphase k (phaseSeed θ)) (blockPerm r) (blockPerm c))) := by
  rw [← phase_seed_leading θ] at h
  have same := dephase_leading (leading_gfun k h) r c
  change leadingBlock (cornerMat k (blockPerm r) (blockPerm c) K) = _ at same
  refine same.trans ?_
  change leadingBlock (cornerMat k (blockPerm r) (blockPerm c) (phaseMat (phaseSeed θ))) = _
  exact leadingBlock_cornerMat_phaseMat _ _ _ _

private theorem psi_permute (B : Mat3) (r c : Equiv.Perm I3) :
    psi (B.submatrix r c) = psi B := by
  simp only [psi_eq, sideSignature_submatrix]

private theorem psi_star_transpose (B : Mat3) :
    psi (Bᵀ.map (starRingEnd ℂ)) = star (psi B) := by
  simp [psi_eq, sideSignature_map_conj, sideSignature_transpose]

/-- Leading-corner changes preserve the two original side signs for the identity action. -/
theorem id_signs {K : Mat6} {p : Seed} {o : ℤˣ} (hK : Hadamard6.IsHadamard K)
    (strict : 0 < seedR p) (matched : MatchedO o p K) (r c : Equiv.Perm I3) :
    let L := cornerMat 0 (blockPerm r) (blockPerm c) K
    0 < osgn o * (psi (rightBlock L)).im ∧ 0 < -osgn o * (psi (lowerBlock L)).im := by
  dsimp only
  rw [psi_rightBlock_cornerMat 0 _ _ hK, psi_lowerBlock_cornerMat 0 _ _ hK]
  change 0 < osgn o * (psi ((rightBlock K).submatrix r (Equiv.refl I3))).im ∧
    0 < -osgn o * (psi ((lowerBlock K).submatrix (Equiv.refl I3) c)).im
  rw [psi_permute, psi_permute]
  exact signs_of_matchedO strict matched

/-- The adjoint interchanges the two side blocks and conjugates their signatures,
so the original orientation also serves after the leading-corner change. -/
theorem adjoint_signs {K : Mat6} {p : Seed} {o : ℤˣ} (hK : Hadamard6.IsHadamard K)
    (strict : 0 < seedR p) (matched : MatchedO o p K) (r c : Equiv.Perm I3) :
    let L := cornerMat 3 (blockPerm r) (blockPerm c) K
    0 < osgn o * (psi (rightBlock L)).im ∧ 0 < -osgn o * (psi (lowerBlock L)).im := by
  dsimp only
  rw [psi_rightBlock_cornerMat 3 _ _ hK, psi_lowerBlock_cornerMat 3 _ _ hK]
  change
    0 < osgn o * (psi (((lowerBlock K)ᵀ.map (starRingEnd ℂ)).submatrix r (Equiv.refl I3))).im ∧
    0 < -osgn o * (psi (((rightBlock K)ᵀ.map (starRingEnd ℂ)).submatrix (Equiv.refl I3) c)).im
  rw [psi_permute, psi_permute, psi_star_transpose, psi_star_transpose]
  obtain ⟨right, left⟩ := signs_of_matchedO strict matched
  constructor
  · simpa only [Complex.star_def, Complex.conj_im, mul_neg, neg_mul] using left
  · simpa only [Complex.star_def, Complex.conj_im, mul_neg, neg_mul, neg_neg] using right

#print axioms read_corner
#print axioms id_signs
#print axioms adjoint_signs
run_cmd do
  for decl in [``read_corner, ``id_signs, ``adjoint_signs] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end NoFourMUBs.SeedAtlas.Mixed.LeadingCorner
