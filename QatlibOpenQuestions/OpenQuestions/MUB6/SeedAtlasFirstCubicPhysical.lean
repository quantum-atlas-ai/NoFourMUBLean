module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicOnLine
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicGap
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCubicRow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# The first seed's physical third jet in the released cubic coordinates
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
open Matrix Metric StoredJacobian
open QatlibOpenQuestions.MUB6.SeedSide
open PhysicalNormalMap (Parameters)
open QuadraticProposal (rowDifference physicalFirst physicalHessian leftParam rightParam)
open CubicDirections (velocity acceleration cube)
open FirstCubicData (pairIndex mixedAt midpointProduct cubicWeight mixedWeight sourceLineTerm sourceLine)
open GramVariation (delta mixed bilinear)
open FirstPredictorOrigin (gramWeights lineJet)
open Center.Seed0
open ForcedCompletion.Seed0 (actualH)

/-- The 16 curvature columns use the order of the published four-by-four table. -/
private theorem pair_indices : ∀ a b : Fin 4,
    leftParam (pairIndex a b) = a ∧ rightParam (pairIndex a b) = b := by
  decide +kernel

/-- The velocity contracted by the integer tensor is the physical phase difference. -/
private theorem velocity_eq (p : Parameters) (i : Fin 30) (k : Fin 6) :
    velocity (fun a => p a) (rowDifference physicalFirst i k) =
      delta (candidateDirection p) (rowIndex i) k := by
  let row := rows (rowIndex i)
  change (∑ j, (physicalFirst (row.1, k) j - physicalFirst (row.2, k) j) * p j) =
    (∑ j, physicalFirst (row.1, k) j * p j) - ∑ j, physicalFirst (row.2, k) j * p j
  simp only [sub_mul, Finset.sum_sub_distrib]

/-- The acceleration contracted by the table uses the same frozen normal coordinates. -/
private theorem acceleration_eq (p : Parameters) (i : Fin 30) (k : Fin 6) :
    acceleration (fun a => p a) (mixedAt i k) = delta (candidateCurvature p) (rowIndex i) k := by
  simp only [acceleration, mixedAt, rowDifference, physicalHessian, (pair_indices _ _).1,
    (pair_indices _ _).2, candidateCurvature, MatchedPhaseError.quadratic, delta,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The physical midpoint prediction equals the projection of the published tensor
in every four-parameter direction, with both real Gram channels in their source order. -/
theorem candidate_eq_source (p : Parameters) : candidate p = sourceLine p := by
  unfold candidate cubic two three
  rw [← map_smul, ← map_neg, ← map_sub]
  apply congrArg (fun x => WithLp.toLp 2 (NormalGram.lift InverseProposal.wq *ᵥ x))
  funext i
  change CubicRow.component (isImag i) _ = ∑ k, sourceLineTerm p i k
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, mixed, bilinear, GramVariation.factors,
    HigherJets.rotate, mul_one, Complex.ofReal_one]
  rw [CubicRow.sum_components]
  apply Finset.sum_congr rfl
  intro k _
  simp only [sourceLineTerm, velocity_eq, acceleration_eq, mixedWeight, cubicWeight]
  rfl

/-- The true third projected jet on the unit sphere satisfies the source budget at seed zero. -/
theorem physical_third_bound (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε)
    (physical : ∀ i k, ‖actualH h v i k‖ = 1) (p : Parameters) (unit : ‖p‖ = 1) :
    ‖lineJet h v p 3 0‖ ≤ (3143 / 1000 : ℝ) := by
  have gap := unit_gap h v hh hv physical p unit
  have estimate := FirstCubicData.physical_cubic_proposal_bound p
  rw [← candidate_eq_source, unit, one_pow, mul_one] at estimate
  exact (norm_le_insert' (lineJet h v p 3 0) (candidate p)).trans
    ((add_le_add estimate gap).trans (by norm_num))

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
