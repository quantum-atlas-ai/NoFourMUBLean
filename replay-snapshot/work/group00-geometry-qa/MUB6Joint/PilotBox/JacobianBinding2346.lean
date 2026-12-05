import MUB6Joint.PilotBox.QuadraticJacobian
import MUB6Joint.PilotBox.QuadraticPhysical2346
import MUB6Joint.PilotBox.ProjectedQJac2346
import MUB6Joint.PilotBox.TangentArithmetic2346
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.JacobianBinding2346
open Matrix TangentArithmetic TensorEnclosures
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open GramVariation (delta)
open DirectDifference (centerProducts normalLift)
open ProjectedPredictor (Normal projected)
open PhysicalNormalMap (Parameters)
open FirstOrderGram (horizontalDirection)
open NormalBasis (xscale normalColumn)
open QuadraticRayJacobian (normalWeight)

private abbrev src := MUB6Joint.PilotBox.Seed2346.tables
private abbrev inv := TangentArithmetic.Seed2346.inverse
private abbrev frame := Group00.seed2346.frame
private abbrev u := TangentArithmetic.corrected frame Group00FrameData.frame2346
private abbrev q := QuadraticPhysical2346.grid
private abbrev du := correctedScale frame
private abbrev dq := QuadraticPhysical2346.den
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
      ProjectedQJac2346.scale = ProjectedQJac2346.midpoint i j * common ∧
    (∑ t, ProjectedTensorBox.width src inv (terms t).products (terms t).sample i j * factors t) *
      ProjectedQJac2346.scale = ProjectedQJac2346.width i j * common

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
    |combined H inv terms i j - SpectralFactor.scaled ProjectedQJac2346.scale ProjectedQJac2346.midpoint i j| ≤
      (ProjectedQJac2346.width i j:ℝ)/(ProjectedQJac2346.widthScale:ℝ) :=
  TensorEnclosures.checked_entry H src inv inside TangentArithmetic.Seed2346.scaled_weights
    terms domain common ProjectedQJac2346.scale (by decide +kernel) (by decide +kernel)
    factors denominators i j (ProjectedQJac2346.midpoint i j) (ProjectedQJac2346.width i j)
    (matches i j).1 (matches i j).2

/-- The second predictor derivative of the normal action meets the seed-specific spectral cap. -/
theorem jet_bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) (v : Normal) :
    ‖projected (TangentDefect.leftMatrix inv) (normalWeight (centerProducts H) (normalLift normalColumn v))
        (delta (horizontalDirection u du p))
        (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 2 0‖ ≤
      (3352213/16384 : ℝ)*‖p‖^2*‖v‖ := by
  rw [QuadraticJacobian.second_action H inv u q du dq (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  have bound := ProjectedQJac2346.operator_bound _ (interval H inside) (MixedTensor.dyad (MixedTensor.dyad p p) v)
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

end MUB6Joint.PilotBox.JacobianBinding2346
