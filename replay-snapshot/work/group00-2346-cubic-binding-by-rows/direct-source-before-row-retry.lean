import MUB6Joint.PilotBox.CubicPredictor
import MUB6Joint.PilotBox.TensorEnclosures
import MUB6Joint.PilotBox.QuadraticPhysical2346
import MUB6Joint.PilotBox.ProjectedCubic2346
import MUB6Joint.PilotBox.TangentArithmetic2346
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.CubicBinding2346
open Matrix TangentArithmetic CubicPredictor TensorColumns
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open GramVariation (delta)
open DirectDifference (centerProducts)
open ProjectedPredictor (projected)
open PhysicalNormalMap (Parameters)
open FirstOrderGram (horizontalDirection)
open PhysicalTensorChannel (sample)
open PhysicalTensorMap (signed)
open TensorEnclosures (Term)

private abbrev src := MUB6Joint.PilotBox.Seed2346.tables
private abbrev B := TangentArithmetic.Seed2346.inverse
private abbrev frame := Group00.seed2346.frame
private abbrev u := TangentArithmetic.corrected frame Group00FrameData.frame2346
private abbrev q := QuadraticPhysical2346.grid
private abbrev du := correctedScale frame
private abbrev dq := QuadraticPhysical2346.den

private def mixedTerm : Term 64 := ⟨signed 2 (mixedProducts u q),sample 2,du*dq⟩
private def pureTerm : Term 64 := ⟨signed 3 (pureProducts u),sample 3,du*(du*du)⟩
private def terms : Fin 4 → Term 64 :=
  ![mixedTerm,mixedTerm.reindex (cubePerm 4 swap),mixedTerm.reindex (cubePerm 4 cycle),pureTerm]
private abbrev dm := ProjectedTensorBox.scale mixedTerm.den
private abbrev dp := ProjectedTensorBox.scale pureTerm.den
private def factors : Fin 4 → ℤ := ![dp,dp,dp,dm]

private theorem domain : ∀ t, 0 < (terms t).den := by decide +kernel
private theorem denominators : ∀ t, ProjectedTensorBox.scale (terms t).den * factors t = dm*dp := by
  decide +kernel

private theorem matches (i : Fin 21) (j : Fin 64) :
    (∑ t, ProjectedTensorBox.midpoint src B (terms t).products (terms t).sample i j * factors t) *
      ProjectedCubic2346.scale = ProjectedCubic2346.midpoint i j * (dm*dp) ∧
    (∑ t, ProjectedTensorBox.width src B (terms t).products (terms t).sample i j * factors t) *
      ProjectedCubic2346.scale = ProjectedCubic2346.width i j * (dm*dp) := by
  revert j
  fin_cases i <;> decide +kernel

/-- The exact physical cubic matrix, used by the projected ray operation, lies in its verified box. -/
theorem interval (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 64) :
    |combined H B u q du dq i j - SpectralFactor.scaled ProjectedCubic2346.scale ProjectedCubic2346.midpoint i j| ≤
      (ProjectedCubic2346.width i j:ℝ)/(ProjectedCubic2346.widthScale:ℝ) := by
  have enclosure := TensorEnclosures.checked_entry H src B inside TangentArithmetic.Seed2346.scaled_weights
    terms domain (dm*dp) ProjectedCubic2346.scale (by decide +kernel) (by decide +kernel)
    factors denominators i j (ProjectedCubic2346.midpoint i j) (ProjectedCubic2346.width i j)
    (matches i j).1 (matches i j).2
  have actual : TensorEnclosures.combined H B terms = CubicPredictor.combined H B u q du dq := by
    simp [TensorEnclosures.combined,Fin.sum_univ_succ,terms,Term.physical_reindex,combined,mixedTerm,pureTerm,
      mixedMatrix,pureMatrix, add_assoc]
  rw [actual] at enclosure
  exact enclosure

/-- Apply the certified box to the physical third derivative along the original quadratic chart. -/
theorem jet_bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) :
    ‖projected (TangentDefect.leftMatrix B) (centerProducts H)
      (delta (horizontalDirection u du p))
      (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 3 0‖ ≤
    ((12968427 / 32768) + (1 / 16384) : ℝ) * ‖p‖^3 := by
  rw [CubicPredictor.action H B u q du dq (by decide +kernel) (by decide +kernel)]
  simpa only [cube_norm] using ProjectedCubic2346.operator_bound _ (interval H inside) (cube p)

#print axioms interval
#print axioms jet_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``jet_bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CubicBinding2346
