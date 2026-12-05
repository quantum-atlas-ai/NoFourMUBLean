import NoFourMUBs.SeedAtlas.EdgeXAtlas
import NoFourMUBs.Step2.MatchedUnique
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierAnchorOrigin
import Lean.Util.CollectAxioms

/-! Connect the explicit zero-parameter Fourier solution to the actual upstream edge atlas. -/
set_option autoImplicit false
set_option warningAsError true

open Hadamard6 NoFourMUBs.Step2 NoFourMUBs.SeedAtlas
open Qatlib.MUB.FourierAnchorOrigin

noncomputable section

namespace NoFourMUBs.OQ.FourierAnchorAtZero

/-- Identify the native block index with the certificate row or column number. -/
def indexEquiv : I6 ≃ Fin 6 := finSumFinEquiv
private def rr : Equiv.Perm I6 := (indexEquiv.trans affineRows).trans indexEquiv.symm
private def cc : Equiv.Perm I6 := (indexEquiv.trans affineCols).trans indexEquiv.symm

private theorem ix_nat (i : I6) : xidx i = (indexEquiv i).val := by
  cases i <;> rfl

theorem canonical_entry (i j : I6) : phaseMat F6phase i j = fourier (indexEquiv i) (indexEquiv j) := by
  have hq : F6phase i j = q0 (indexEquiv i) (indexEquiv j) := by
    simp only [F6phase, Matrix.of_apply, q0, powers, ix_nat]
    ring
  change Complex.exp (((F6phase i j : ℝ) : ℂ) * Complex.I) = _
  rw [hq, exp_q0]

/-- The expanded permanent uses the exact six terms of the native side signature. -/
theorem native_signature (X : Mat3) :
    NoFourMUBs.SeedAtlas.psi X = Qatlib.MUB.FourierAnchorOrigin.psi X := by
  simp only [NoFourMUBs.SeedAtlas.psi, Qatlib.MUB.FourierAnchorOrigin.psi,
    NoFourMUBs.Step2.permanent3_expand, Qatlib.MUB.FourierAnchorOrigin.permanent3]

/-- The native edge signature itself equals -3 on the PH0 side. -/
theorem native_signature_origin :
    NoFourMUBs.SeedAtlas.psi Qatlib.MUB.FourierAnchorOrigin.B = -3 :=
  (native_signature _).trans signature_B

private theorem affine_entry (i j : I6) :
    fourierHadamard.1 i j = affineAtOne (zeta^2) (indexEquiv i) (indexEquiv j) := by
  rw [zeta_sq_standard_omega]
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [fourierHadamard, affineFourierMatrix, standardOmega, affineAtOne, indexEquiv, finSumFinEquiv]

/-- The upstream Fourier representative and the literal phase origin used by the checker
are equivalent using the two explicit permutations, with no phase multipliers. -/
theorem equivalent_canonical_origin : Equivalent fourierHadamard.1 (phaseMat F6phase) := by
  have he : reindexMatrix rr cc (phaseMat F6phase) = fourierHadamard.1 := by
    ext i j
    change phaseMat F6phase (rr i) (cc j) = _
    rw [canonical_entry, affine_entry]
    simpa [rr, cc] using congrArg
      (fun M : Matrix (Fin 6) (Fin 6) ℂ => M (indexEquiv i) (indexEquiv j)) affine_reordering
  have h := equivalent_reindexMatrix rr cc (phaseMat F6phase)
  rw [he] at h
  exact equivalent_symm h

/-- For the actual edge certificate only its zero chart value must be identified. -/
theorem covered_of_at_zero (E : NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hr : 0 ≤ E.r) (h0 : phaseMat (E.Q 0) = phaseMat F6phase) :
    CoveredMatrix E.Ball fourierHadamard.1 := by
  apply NoFourMUBs.SeedAtlas.EdgeX.fourier_of_edge (w := 0)
  · simpa [wnorm] using hr
  · rw [h0]
    exact equivalent_canonical_origin

/-- The published 22-normal-coordinate contraction at w=0 supplies the anchor
when its selected lift encodes the edge chart. -/
theorem covered_of_unique_origin (E : NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hr : 0 ≤ E.r) (X : NormalVector →ₗ[ℝ] PhaseMatrix)
    (Y : (Fin 31 → ℝ) →ₗ[ℝ] NormalVector) (tau : ℝ) (htau : 0 ≤ tau)
    (selected : NormalVector) (hs : normalNorm selected ≤ tau)
    (solution : Y (augmentedResiduals (centreLift X selected)) = 0)
    (unique : ∃! z, normalNorm z ≤ tau ∧ Y (augmentedResiduals (centreLift X z)) = 0)
    (chart : ∀ i j, phaseMat (E.Q 0) i j = centreLift X selected (indexEquiv i) (indexEquiv j)) :
    CoveredMatrix E.Ball fourierHadamard.1 := by
  obtain ⟨_, h⟩ := unique_wholeball_origin X Y tau htau selected hs solution unique
  apply covered_of_at_zero E hr
  ext i j
  rw [chart, canonical_entry, h]

#print axioms native_signature_origin
#print axioms equivalent_canonical_origin
#print axioms covered_of_unique_origin

run_cmd do
  for n in #[``native_signature_origin, ``equivalent_canonical_origin, ``covered_of_at_zero, ``covered_of_unique_origin] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} imports {a}"

end NoFourMUBs.OQ.FourierAnchorAtZero
