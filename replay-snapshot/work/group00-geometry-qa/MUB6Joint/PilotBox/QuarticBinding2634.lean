import MUB6Joint.PilotBox.QuarticPredictor
import MUB6Joint.PilotBox.QuadraticPhysical2634
import MUB6Joint.PilotBox.ProjectedQuartic2634
import MUB6Joint.PilotBox.TangentArithmetic2634
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.QuarticBinding2634
open Matrix TangentArithmetic TensorColumns TensorEnclosures
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open GramVariation (delta)
open DirectDifference (centerProducts)
open ProjectedPredictor (projected)
open PhysicalNormalMap (Parameters)
open FirstOrderGram (horizontalDirection)

private abbrev src := MUB6Joint.PilotBox.Seed2634.tables
private abbrev inv := TangentArithmetic.Seed2634.inverse
private abbrev frame := Group00.seed2634.frame
private abbrev u := TangentArithmetic.corrected frame Group00FrameData.frame2634
private abbrev q := QuadraticPhysical2634.grid
private abbrev du := correctedScale frame
private abbrev dq := QuadraticPhysical2634.den
private abbrev terms := QuarticPredictor.terms u q du dq
private abbrev dQ := ProjectedTensorBox.scale (QuarticPredictor.quadTerm q dq).den
private abbrev dM := ProjectedTensorBox.scale (QuarticPredictor.mixedTerm u q du dq).den
private abbrev dU := ProjectedTensorBox.scale (QuarticPredictor.pureTerm u du).den
private abbrev common := dQ*dM*dU
private def factors : Fin 10 → ℤ := ![dM*dU,dM*dU,dM*dU,dQ*dU,dQ*dU,dQ*dU,dQ*dU,dQ*dU,dQ*dU,dQ*dM]

private theorem domain : ∀ t, 0 < (terms t).den := by decide +kernel
private theorem denominators : ∀ t, ProjectedTensorBox.scale (terms t).den * factors t = common := by
  decide +kernel

private def entryMatch (i : Fin 21) (j : Fin 256) : Prop :=
    (∑ t, ProjectedTensorBox.midpoint src inv (terms t).products (terms t).sample i j * factors t) *
      ProjectedQuartic2634.scale = ProjectedQuartic2634.midpoint i j * common ∧
    (∑ t, ProjectedTensorBox.width src inv (terms t).products (terms t).sample i j * factors t) *
      ProjectedQuartic2634.scale = ProjectedQuartic2634.width i j * common

private instance (i : Fin 21) (j : Fin 256) : Decidable (entryMatch i j) := by
  unfold entryMatch
  infer_instance

private theorem matches (i : Fin 21) (j : Fin 256) : entryMatch i j := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 8 32).surjective j
  revert b
  fin_cases i <;> fin_cases a <;> decide +kernel

/-- The finite enclosure binds every entry of the physical fourth-order matrix. -/
theorem interval (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 256) :
    |combined H inv terms i j - SpectralFactor.scaled ProjectedQuartic2634.scale ProjectedQuartic2634.midpoint i j| ≤
      (ProjectedQuartic2634.width i j:ℝ)/(ProjectedQuartic2634.widthScale:ℝ) :=
  TensorEnclosures.checked_entry H src inv inside TangentArithmetic.Seed2634.scaled_weights
    terms domain common ProjectedQuartic2634.scale (by decide +kernel) (by decide +kernel)
    factors denominators i j (ProjectedQuartic2634.midpoint i j) (ProjectedQuartic2634.width i j)
    (matches i j).1 (matches i j).2

/-- Fourth residual derivative of the actual quadratic predictor at seed 2634. -/
theorem jet_bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) :
    ‖projected (TangentDefect.leftMatrix inv) (centerProducts H)
        (delta (horizontalDirection u du p))
        (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 4 0‖ ≤ (23928195/65536 : ℝ)*‖p‖^4 := by
  rw [QuarticPredictor.action H inv u q du dq (by decide +kernel) (by decide +kernel)]
  have bound := ProjectedQuartic2634.operator_bound _ (interval H inside) (fourth p)
  rw [fourth_norm] at bound
  convert bound using 1
  norm_num

#print axioms interval
#print axioms jet_bound
run_cmd do
  for decl in [``interval,``jet_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.QuarticBinding2634
