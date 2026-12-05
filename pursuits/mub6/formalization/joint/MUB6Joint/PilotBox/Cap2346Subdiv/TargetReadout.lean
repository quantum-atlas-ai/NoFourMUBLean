import MUB6Joint.PilotBox.Cap2346Subdiv.Readback
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation (Phase)
open MatchedPhaseError (flatten)
open NormalBasis (Cell)
open CornerOutputMatrix (action real_matrix action_mul)
open Cap2346Output (backData backScale phaseData phaseScale rawCorner)

private def columns36 {m : ℕ} (A : Matrix (Fin m) (Fin 36) ℤ) : Matrix (Fin m) Cell ℤ :=
  Matrix.of fun i p => A i ⟨6*p.1.val+p.2.val, by omega⟩

/-- The target tangent frame multiplied by the original radius. -/
noncomputable def targetBack : Matrix (Fin 4) (Fin 4) ℝ :=
  real_matrix backData backScale

/-- The four unscaled phase differences at the ordered target corner of cap 1. -/
def cornerRead (P : Phase) : Fin 4 → ℝ :=
  ![P 1 1 - P 1 5 - P 2 1 + P 2 5,
    P 1 4 - P 1 5 - P 2 4 + P 2 5,
    P 0 1 - P 0 5 - P 2 1 + P 2 5,
    P 0 4 - P 0 5 - P 2 4 + P 2 5]

private theorem read_back (P : Phase) :
    action targetBack (targetRead P) =
      Matrix.toEuclideanLin ((columns36 rawCorner).map (Int.cast : ℤ → ℝ)) (flatten P) := by
  apply PiLp.ext
  intro i
  change (targetBack *ᵥ (real_matrix (columns36 phaseData) phaseScale *ᵥ
      fun j => flatten P j)) i =
    (((columns36 rawCorner).map (Int.cast : ℤ → ℝ)) *ᵥ fun j => flatten P j) i
  rw [Matrix.mulVec_mulVec]
  have h : targetBack * real_matrix (columns36 phaseData) phaseScale =
      (columns36 rawCorner).map (Int.cast : ℤ → ℝ) := Cap2346Output.target_read
  rw [h]

private theorem read_components (P : Phase) (i : Fin 4) :
    Matrix.toEuclideanLin ((columns36 rawCorner).map (Int.cast : ℤ → ℝ)) (flatten P) i =
      cornerRead P i := by
  change (∑ p : Cell, (columns36 rawCorner i p : ℝ) * P p.1 p.2) = _
  rw [Fintype.sum_prod_type]
  fin_cases i <;>
    norm_num [cornerRead, columns36, rawCorner, Fin.sum_univ_succ] <;> ring

private theorem inverse_real :
    targetBack * (Rat.castHom ℝ).mapMatrix targetInverse = 1 := by
  have cast := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℚ => (Rat.castHom ℝ).mapMatrix A)
    target_inverse
  have backing : (Rat.castHom ℝ).mapMatrix
      (Matrix.of fun i j => (backData i j : ℚ) / backScale) = targetBack := by
    ext i j
    simp [targetBack, real_matrix, RingHom.mapMatrix_apply]
  rwa [map_mul, map_one, backing] at cast

private theorem offset_back (t : ℝ) :
    action targetBack (targetOffset t) =
      WithLp.toLp 2 (fun j => 2*t*(capWinding j : ℝ) - (targetCenter j : ℝ)) := by
  change action targetBack (action ((Rat.castHom ℝ).mapMatrix targetInverse)
    (WithLp.toLp 2 (fun j => 2*t*(capWinding j : ℝ) - (targetCenter j : ℝ)))) = _
  rw [action_mul, inverse_real]
  apply PiLp.ext
  intro i
  simp [action, Matrix.toEuclideanLin]

/-- The computed normalized target coordinates reconstruct the exact physical
corner readout plus the published winding and with the published target center. -/
theorem target_readout (P : Phase) (t : ℝ) (i : Fin 4) :
    (targetCenter i : ℝ) + (action targetBack (targetRead P + targetOffset t)) i =
      cornerRead P i + 2*t*(capWinding i : ℝ) := by
  rw [map_add, read_back, offset_back, PiLp.add_apply, read_components]
  change (targetCenter i : ℝ) + (cornerRead P i +
      (2*t*(capWinding i : ℝ) - (targetCenter i : ℝ))) = _
  ring

#print axioms target_readout
run_cmd do
  for ax in ← Lean.collectAxioms ``target_readout do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346Subdiv
