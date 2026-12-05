import MUB6Joint.PilotBox.QuadraticJacobian
import MUB6Joint.PilotBox.QuadraticPhysical2634
import MUB6Joint.PilotBox.ProjectedQJac2634
import MUB6Joint.PilotBox.TangentArithmetic2634
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.JacobianBinding2634
open Matrix TangentArithmetic TensorEnclosures
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open GramVariation (delta)
open DirectDifference (centerProducts normalLift)
open ProjectedPredictor (Normal projected)
open PhysicalNormalMap (Parameters)
open FirstOrderGram (horizontalDirection)
open NormalBasis (xscale normalColumn)
open QuadraticRayJacobian (normalWeight)

private abbrev src := MUB6Joint.PilotBox.Seed2634.tables
private abbrev inv := TangentArithmetic.Seed2634.inverse
private abbrev frame := Group00.seed2634.frame
private abbrev u := TangentArithmetic.corrected frame Group00FrameData.frame2634
private abbrev q := QuadraticPhysical2634.grid
private abbrev du := correctedScale frame
private abbrev dq := QuadraticPhysical2634.den
private abbrev terms := QuadraticJacobian.secondTerms u q du dq
private abbrev dQ := ProjectedTensorBox.scale (terms 0).den
private abbrev dU := ProjectedTensorBox.scale (terms 1).den
private abbrev common := dQ*dU
private def factors : Fin 2 → ℤ := ![dU,dQ]

private theorem domain : ∀ t, 0 < (terms t).den := by decide +kernel
private theorem denominators : ∀ t, ProjectedTensorBox.scale (terms t).den * factors t = common := by
  decide +kernel

private def entryMatch (i : Fin 21) (j : Fin 336) : Prop :=
    (∑ t, ProjectedTensorBox.midpoint src inv (terms t).products (terms t).sample i j * factors t) *
      ProjectedQJac2634.scale = ProjectedQJac2634.midpoint i j * common ∧
    (∑ t, ProjectedTensorBox.width src inv (terms t).products (terms t).sample i j * factors t) *
      ProjectedQJac2634.scale = ProjectedQJac2634.width i j * common

private instance (i : Fin 21) (j : Fin 336) : Decidable (entryMatch i j) := by
  unfold entryMatch
  infer_instance

private theorem matches (i : Fin 21) (j : Fin 336) : entryMatch i j := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 16 21).surjective j
  revert b
  fin_cases i <;> fin_cases a <;> decide +kernel

/-- The interval entries enclose the second derivative matrix of the genuine normal action. -/
theorem interval (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 336) :
    |combined H inv terms i j - SpectralFactor.scaled ProjectedQJac2634.scale ProjectedQJac2634.midpoint i j| ≤
      (ProjectedQJac2634.width i j:ℝ)/(ProjectedQJac2634.widthScale:ℝ) :=
  TensorEnclosures.checked_entry H src inv inside TangentArithmetic.Seed2634.scaled_weights
    terms domain common ProjectedQJac2634.scale (by decide +kernel) (by decide +kernel)
    factors denominators i j (ProjectedQJac2634.midpoint i j) (ProjectedQJac2634.width i j)
    (matches i j).1 (matches i j).2

/-- The second predictor derivative of the normal action meets the seed-specific spectral cap. -/
theorem jet_bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) (v : Normal) :
    ‖projected (TangentDefect.leftMatrix inv) (normalWeight (centerProducts H) (normalLift normalColumn v))
        (delta (horizontalDirection u du p))
        (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 2 0‖ ≤
      (13513261/65536 : ℝ)*‖p‖^2*‖v‖ := by
  rw [QuadraticJacobian.second_action H inv u q du dq (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  have bound := ProjectedQJac2634.operator_bound _ (interval H inside) (MixedTensor.dyad (MixedTensor.dyad p p) v)
  simp only [MixedTensor.dyad_norm] at bound
  convert bound using 1
  norm_num [pow_two,mul_assoc]

#print axioms interval
#print axioms jet_bound
run_cmd do
  for decl in [``interval,``jet_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.JacobianBinding2634
