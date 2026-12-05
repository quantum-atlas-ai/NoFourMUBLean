import MUB6Joint.PilotBox.QuadraticPhysical2598
import MUB6Joint.PilotBox.CenteredSecond2598
import MUB6Joint.PilotBox.ProjectedFirst
import MUB6Joint.PilotBox.MixedCoefficient
import MUB6Joint.PilotBox.TangentControl2598
import MUB6Joint.PilotBox.PredictorOriginJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.SecondBinding2598
open Matrix TangentArithmetic
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open DirectDifference (centerProducts)
open GramVariation (Phase delta bilinear)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (projected)
open HigherJets (project)
open MatchedPhaseError (quadratic tangent)
open SourceChartCoordinates (quadraticColumn)
open ProjectedTensorBox
open MixedCoefficient (quarter)

private abbrev src := MUB6Joint.PilotBox.Seed2598.tables
private abbrev inv := TangentArithmetic.Seed2598.inverse
private abbrev u := Group00.seed2598.frame
private abbrev m := Group00FrameData.frame2598
private abbrev uGrid := corrected u m
private abbrev uScale := correctedScale u
private abbrev qGrid := QuadraticPhysical2598.grid
private abbrev qScale := QuadraticPhysical2598.den

/-- Signed first and second derivative products used in the second predictor coefficient. -/
def firstProducts : Products 16 := ProjectedFirst.numerators qGrid

/-- Signed products of tangent row differences for the two parameter directions. -/
def secondProducts : Products 16 := MixedCoefficient.numerators uGrid uGrid

private abbrev ds := scale (uScale*uScale)
private abbrev df := scale qScale

private theorem row_match (i : Fin 21) (j : Fin 16) :
    (midpoint src inv firstProducts id i j * ds + midpoint src inv secondProducts quarter i j * df) *
      CenteredSecond2598.scale = CenteredSecond2598.midpoint i j * (df*ds) ∧
    (width src inv firstProducts id i j * ds + width src inv secondProducts quarter i j * df) *
      CenteredSecond2598.scale = CenteredSecond2598.width i j * (df*ds) := by
  revert j
  fin_cases i <;> decide +kernel

/-- The full second predictor coefficient as a single physical matrix. -/
noncomputable def physicalSum (H : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 21) (Fin 16) ℝ :=
  physical H inv firstProducts id qScale + physical H inv secondProducts quarter (uScale*uScale)

private theorem interval (H : Matrix (Fin 6) (Fin 6) ℂ)
    (h : ∀ i j, (box src (1/2^26) i j).Mem (H i j)) (i : Fin 21) (j : Fin 16) :
    |physicalSum H i j - (CenteredSecond2598.midpoint i j:ℝ)/(CenteredSecond2598.scale:ℝ)| ≤
      (CenteredSecond2598.width i j:ℝ)/(CenteredSecond2598.scale:ℝ) := by
  have eQ := entry_mem src H h TangentArithmetic.Seed2598.scaled_weights
    inv firstProducts id qScale (by decide +kernel) i j
  have eU := entry_mem src H h TangentArithmetic.Seed2598.scaled_weights
    inv secondProducts quarter (uScale*uScale) (by decide +kernel) i j
  have nzf : (df:ℝ) ≠ 0 := by exact_mod_cast (show df ≠ 0 by decide +kernel)
  have nzs : (ds:ℝ) ≠ 0 := by exact_mod_cast (show ds ≠ 0 by decide +kernel)
  have nzc : (CenteredSecond2598.scale:ℝ) ≠ 0 := by
    exact_mod_cast (show CenteredSecond2598.scale ≠ 0 by decide +kernel)
  have hM : (midpoint src inv firstProducts id i j : ℝ)/(df:ℝ) +
      (midpoint src inv secondProducts quarter i j : ℝ)/(ds:ℝ) =
      (CenteredSecond2598.midpoint i j : ℝ)/(CenteredSecond2598.scale:ℝ) := by
    have exact_m :
        ((midpoint src inv firstProducts id i j:ℝ)*(ds:ℝ) +
          (midpoint src inv secondProducts quarter i j:ℝ)*(df:ℝ))*(CenteredSecond2598.scale:ℝ) =
          (CenteredSecond2598.midpoint i j:ℝ)*((df:ℝ)*(ds:ℝ)) := by
      exact_mod_cast (row_match i j).1
    field_simp [nzf, nzs, nzc]
    linear_combination exact_m
  have hW : (width src inv firstProducts id i j : ℝ)/(df:ℝ) +
      (width src inv secondProducts quarter i j : ℝ)/(ds:ℝ) =
      (CenteredSecond2598.width i j : ℝ)/(CenteredSecond2598.scale:ℝ) := by
    have exact_r :
        ((width src inv firstProducts id i j:ℝ)*(ds:ℝ) +
          (width src inv secondProducts quarter i j:ℝ)*(df:ℝ))*(CenteredSecond2598.scale:ℝ) =
          (CenteredSecond2598.width i j:ℝ)*((df:ℝ)*(ds:ℝ)) := by
      exact_mod_cast (row_match i j).2
    field_simp [nzf, nzs, nzc]
    linear_combination exact_r
  unfold physicalSum
  rw [Matrix.add_apply, ← hM, ← hW]
  have errors :
      physical H inv firstProducts id qScale i j +
        physical H inv secondProducts quarter (uScale*uScale) i j -
        ((midpoint src inv firstProducts id i j : ℝ)/(df:ℝ) +
          (midpoint src inv secondProducts quarter i j : ℝ)/(ds:ℝ)) =
      (physical H inv firstProducts id qScale i j -
        (midpoint src inv firstProducts id i j : ℝ)/(df:ℝ)) +
      (physical H inv secondProducts quarter (uScale*uScale) i j -
        (midpoint src inv secondProducts quarter i j : ℝ)/(ds:ℝ)) := by
    ring
  rw [errors]
  exact (abs_add_le _ _).trans (add_le_add eQ eU)

/-- The checked combined box bounds the genuine second residual jet on the physical center. -/
theorem bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i j, (box src (1/2^26) i j).Mem (H i j)) (p : Parameters) :
    ‖projected (TangentDefect.leftMatrix inv) (centerProducts H)
      (delta (tangent TangentControl2598.phaseFrame p))
      (delta (quadratic (quadraticColumn QuadraticFrameNorm.columns2598) p)) 2 0‖ ≤
        (1/32768 : ℝ)*‖p‖^2 := by
  rw [PredictorOriginJets.second, ← QuadraticPhysical2598.along,
    ProjectedFirst.action H inv qGrid qScale (by decide +kernel)]
  have neg :
      bilinear (fun i k => -centerProducts H i k) (tangent TangentControl2598.phaseFrame p)
        (tangent TangentControl2598.phaseFrame p) =
      -bilinear (centerProducts H) (tangent TangentControl2598.phaseFrame p)
        (tangent TangentControl2598.phaseFrame p) := by
    funext i
    simp only [bilinear, neg_mul, Finset.sum_neg_distrib, Pi.neg_apply]
  rw [sub_eq_add_neg, ← map_neg, ← neg]
  have mix :
      project (TangentDefect.leftMatrix inv) (bilinear (fun i k => -centerProducts H i k)
        (tangent TangentControl2598.phaseFrame p) (tangent TangentControl2598.phaseFrame p)) =
        Matrix.toEuclideanLin (physical H inv secondProducts quarter (uScale*uScale))
          (MixedTensor.dyad p p) := by
    apply MixedTensor.action
    intro i j k
    exact MixedCoefficient.column H inv uGrid uGrid uScale uScale
      (by decide +kernel) (by decide +kernel) i j k
  rw [mix]
  have sum_eq : Matrix.toEuclideanLin (physicalSum H) (MixedTensor.dyad p p) =
      Matrix.toEuclideanLin (physical H inv firstProducts id qScale) (MixedTensor.dyad p p) +
      Matrix.toEuclideanLin (physical H inv secondProducts quarter (uScale*uScale)) (MixedTensor.dyad p p) := by
    apply PiLp.ext
    intro i
    change ((physical H inv firstProducts id qScale + physical H inv secondProducts quarter (uScale*uScale))
        *ᵥ (fun k => MixedTensor.dyad p p k)) i =
      (physical H inv firstProducts id qScale *ᵥ (fun k => MixedTensor.dyad p p k)) i +
      (physical H inv secondProducts quarter (uScale*uScale) *ᵥ (fun k => MixedTensor.dyad p p k)) i
    rw [Matrix.add_mulVec]
    rfl
  simpa only [sum_eq, firstProducts] using
    CenteredSecond2598.norm_le (physicalSum H) (interval H inside) p

#print axioms bound
run_cmd do
  for ax in ← Lean.collectAxioms ``bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SecondBinding2598
