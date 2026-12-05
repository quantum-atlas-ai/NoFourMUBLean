import MUB6Joint.SideSigns.Cap2346PhaseSides
import MUB6Joint.SideSigns.SignatureRead
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.SideSigns.Cap2346Sides
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open SignatureRead (flat physicalBlock)

private abbrev ix : I6 ≃ Fin 6 := finSumFinEquiv

/-- Native row permutation with the selected ordered leading corner. -/
noncomputable def nativeRows : Equiv.Perm I6 :=
  (ix.trans (Equiv.ofBijective rows (by decide +kernel))).trans ix.symm

/-- Native column permutation with the selected ordered leading corner. -/
noncomputable def nativeCols : Equiv.Perm I6 :=
  (ix.trans (Equiv.ofBijective cols (by decide +kernel))).trans ix.symm

/-- Represent the same real phase array in the original six-dimensional matrix indexing. -/
def nativePhase (Q : Square ℝ) : RMat6 := fun i j => Q (ix i) (ix j)

private theorem read_rows (a : I6) : ix (nativeRows a) = rows (ix a) := by
  simp [nativeRows]

private theorem read_cols (b : I6) : ix (nativeCols b) = cols (ix b) := by
  simp [nativeCols]

private theorem right_row : ∀ i j : Fin 3, rowIdx false (flat i j) = ix (.inl i) := by decide +kernel
private theorem right_col : ∀ i j : Fin 3, colIdx false (flat i j) = ix (.inr j) := by decide +kernel
private theorem lower_row : ∀ i j : Fin 3, rowIdx true (flat i j) = ix (.inr i) := by decide +kernel
private theorem lower_col : ∀ i j : Fin 3, colIdx true (flat i j) = ix (.inl j) := by decide +kernel

private theorem signature_exp (v : Fin 9 → ℝ) :
    psi (physicalBlock v) =
      dephasedSignature (fun i => Complex.exp ((freeAngles v i : ℂ) * Complex.I)) :=
  SignatureRead.original_signature v

/-- The two numerical signs refer to the actual redephased right and lower
blocks of the published corner, with the orientation of target 2711. -/
theorem native_signed (Q : Square ℝ) (w : Fin 4 → ℝ)
    (hw : ∀ i, |w i| ≤ (Group00.seed2346.radius : ℝ)) (tube : InTube Q w)
    (had : Hadamard6.IsHadamard (phaseMat (nativePhase Q))) :
    let L := cornerMat 0 nativeRows nativeCols (phaseMat (nativePhase Q))
    (1 : ℝ) / 20 < (psi (NoFourMUBs.Step2.rightBlock L)).im ∧ (psi (NoFourMUBs.Step2.lowerBlock L)).im < -(1 : ℝ) / 20 := by
  dsimp only
  rw [Mixed.psi_rightBlock_cornerMat 0 _ _ had, Mixed.psi_lowerBlock_cornerMat 0 _ _ had]
  have B : (Matrix.of fun i j =>
      gfun 0 (phaseMat (nativePhase Q)) (nativeRows (.inl i)) (nativeCols (.inr j))) =
      physicalBlock (side Q false) := by
    ext i j
    change Complex.exp ((Q (ix (nativeRows (.inl i))) (ix (nativeCols (.inr j))) : ℂ)*Complex.I) =
      Complex.exp ((side Q false (flat i j) : ℂ)*Complex.I)
    rw [read_rows, read_cols, side, right_row, right_col]
  have C : (Matrix.of fun i j =>
      gfun 0 (phaseMat (nativePhase Q)) (nativeRows (.inr i)) (nativeCols (.inl j))) =
      physicalBlock (side Q true) := by
    ext i j
    change Complex.exp ((Q (ix (nativeRows (.inr i))) (ix (nativeCols (.inl j))) : ℂ)*Complex.I) =
      Complex.exp ((side Q true (flat i j) : ℂ)*Complex.I)
    rw [read_rows, read_cols, side, lower_row, lower_col]
  rw [B, C, signature_exp, signature_exp]
  constructor
  · simpa only [ite_false, Bool.false_eq_true, one_mul] using signed Q w false hw tube
  · have h := signed Q w true hw tube
    simp only [ite_true, neg_mul, one_mul] at h
    linarith only [h]

#print axioms native_signed
run_cmd do
  for ax in ← Lean.collectAxioms ``native_signed do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns.Cap2346Sides
