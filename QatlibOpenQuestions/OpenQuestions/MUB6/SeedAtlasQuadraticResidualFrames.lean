module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalQuadraticResidual
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasQuadraticProposalAlignment

/-!
# The two phase differences in the first residual use the published physical frames
oq_supports: mub6
-/

@[expose] public section

open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.QuadraticProposal
open QatlibOpenQuestions.MUB6.SeedSide
open NormalBasis NormalGram StoredJacobian ExactCenterGram
open ForcedCompletion.Seed0 (actualH all_entries)
open Center.Seed0

/-- The actual four-parameter phase chart uses this source normal-frame column. -/
noncomputable def physicalHessian (p : Cell) (j : Fin 16) : ℝ :=
  SourceChartCoordinates.quadraticColumn (HessianTensorTransport.coefficients FirstHessian.proposal)
    (leftParam j) (rightParam j) p.1 p.2

noncomputable def physicalFirst (p : Cell) (j : Fin 4) : ℝ := (FirstTangent.u0 p j:ℝ)

def rowDifference {n : Type*} (m : Matrix Cell n ℝ) (i : K) (k : Fin 6) (j : n) : ℝ :=
  m ((rows (rowIndex i)).1,k) j - m ((rows (rowIndex i)).2,k) j

theorem first_difference (i : K) (k : Fin 6) (j : Fin 4) :
    (uDiff i k j:ℝ)/(FirstTangent.uDen:ℝ)=rowDifference physicalFirst i k j := by
  simp only [uDiff,rowDifference,physicalFirst,FirstTangent.u0,Int.cast_sub,Rat.cast_div,
    Rat.cast_intCast,sub_div]

theorem hessian_difference (i : K) (k : Fin 6) (j : Fin 16) :
    (hDiff i k j:ℝ)/(FirstTangent.uDen:ℝ)=rowDifference physicalHessian i k j := by
  let p := rows (rowIndex i)
  change ((hNum p.1 k j-hNum p.2 k j:ℤ):ℝ)/(FirstTangent.uDen:ℝ) =
    physicalHessian (p.1,k) j-physicalHessian (p.2,k) j
  rw [Int.cast_sub,sub_div]
  exact congrArg₂ (fun x y : ℝ => x-y) (coefficient_at (p.1,k) j).symm (coefficient_at (p.2,k) j).symm

noncomputable def frameResidual (h : H6) (i : K) (j : Fin 16) : ℝ :=
  ∑ k, (secondWeight h i k*rowDifference physicalFirst i k (leftParam j)*
      rowDifference physicalFirst i k (rightParam j) +
    weighted h i k*rowDifference physicalHessian i k j)

theorem frameResidual_eq (h : H6) (i : K) (j : Fin 16) :
    frameResidual h i j = physicalResidual h i j := by
  simp only [residual_terms,first_difference,hessian_difference,frameResidual]

theorem true_center_frame_entry (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (i : K) (j : Fin 16) :
    |frameResidual (actualH h v) i j| ≤ (absNum i j:ℝ)/(scale:ℝ) := by
  rw [frameResidual_eq]
  exact entry_bound _ (all_entries h v hh hv) i j

/-- This uses the same real H₀ proposal as the spectral test and the same U₀ proposal
as the first-order residual. -/
theorem true_center_frame_residual (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    (∑ i, ∑ j, (frameResidual (actualH h v) i j)^2) ≤ (201/10^6:ℝ)^2 := by
  simp only [frameResidual_eq]
  exact actual_center_bound h v hh hv

end QatlibOpenQuestions.MUB6.SeedAtlas.QuadraticProposal
