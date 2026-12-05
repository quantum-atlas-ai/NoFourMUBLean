import MUB6Joint.FourierEdgeSignature
import NoFourMUBs.X.Frame
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

/-! The actual four F6-012 readouts give invertible coordinates on the original tangent space at F6. -/
namespace MUB6Joint.FourierEdgeChartOrigin
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2

/-- Leading phase read relative to its row and column origins. -/
private def corner (P : RMat6) (a b : Fin 3) : ℝ :=
  P (.inl a) (.inl b) - P (.inl a) (.inl 0) - P (.inl 0) (.inl b) + P (.inl 0) (.inl 0)

/-- Three leading phase coordinates and the signed right-block readout in the original F6-012 chart. -/
noncomputable def readout (P : RMat6) (i : Fin 4) : ℝ :=
  ![corner P 1 1 - Real.pi / 3, corner P 1 2 - 2 * Real.pi / 3,
    corner P 2 1 - 2 * Real.pi / 3, -2 * (psi (rightBlock (phaseMat P))).im] i

/-- Coordinate Jacobian at the origin, in the ordered basis of the released Fourier frame. -/
def originJac : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1; -24, 12, 24, -12]

/-- The original four coordinates have independent differentials on the tangent space. -/
theorem origin_det : originJac.det = -48 := by decide +kernel

private theorem corner_line (P ν : RMat6) (a b : Fin 3) (t : ℝ) :
    corner (P + t • ν) a b = corner P a b + t * corner ν a b := by
  simp only [corner, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem three_slopes (w : Fin 4 → ℝ) :
    corner (tang X.V w) 1 1 = w 0 + w 2 ∧
    corner (tang X.V w) 1 2 = w 1 ∧
    corner (tang X.V w) 2 1 = w 3 := by
  norm_num [corner, X.tang_apply, X.sum_fin4, X.V, X.vz, X.sg, X.al, X.be]
  constructor
  · ring
  · constructor <;> ring

private theorem signed_slope (w : Fin 4 → ℝ) :
    let v := SideSigns.freeAngles (FourierEdgeSignature.rightPhases (tang X.V w))
    -24 * v 0 + 12 * v 1 + 12 * v 2 - 6 * v 3 =
      -24 * w 0 + 12 * w 1 + 24 * w 2 - 12 * w 3 := by
  dsimp only
  norm_num [SideSigns.freeAngles, FourierEdgeSignature.rightPhases, X.tang_apply,
    X.sum_fin4, X.V, X.vz, X.sg, X.al, X.be]
  ring

private theorem along_corner (ν : RMat6) (a b : Fin 3) (shift : ℝ) :
    HasDerivAt (fun t : ℝ => corner (F6phase + t • ν) a b - shift) (corner ν a b) 0 := by
  simp_rw [corner_line]
  exact ((((hasDerivAt_id (0 : ℝ)).mul_const (corner ν a b)).const_add (corner F6phase a b)).sub_const shift)

/-- Readout derivatives on every tangent ray agree with the exact Jacobian in the released frame. -/
theorem tangent_deriv (w : Fin 4 → ℝ) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => readout (F6phase + t • tang X.V w) i)
      (∑ j : Fin 4, (originJac i j : ℝ) * w j) 0 := by
  obtain ⟨h0,h1,h2⟩ := three_slopes w
  fin_cases i
  · simpa [readout, originJac, Fin.sum_univ_four, h0] using
      along_corner (tang X.V w) 1 1 (Real.pi / 3)
  · simpa [readout, originJac, Fin.sum_univ_four, h1] using
      along_corner (tang X.V w) 1 2 (2 * Real.pi / 3)
  · simpa [readout, originJac, Fin.sum_univ_four, h2] using
      along_corner (tang X.V w) 2 1 (2 * Real.pi / 3)
  · have h := FourierEdgeSignature.physical_deriv (tang X.V w)
    dsimp only at h
    convert h using 1
    · rfl
    · simp only [signed_slope w]
      norm_num [originJac, Fin.sum_univ_four]
      ring

#print axioms origin_det
#print axioms tangent_deriv
run_cmd do
  for decl in #[``origin_det, ``tangent_deriv] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.FourierEdgeChartOrigin
