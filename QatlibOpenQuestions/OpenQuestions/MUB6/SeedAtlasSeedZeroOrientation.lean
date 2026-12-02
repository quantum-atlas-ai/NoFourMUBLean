module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSignatureContinuation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFullStrictSeed

/-!
# The original full seed ellipsoid fixes both component signs
oq_supports: mub6
-/

@[expose] public section

open Metric Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SignatureContinuation

open QatlibOpenQuestions.MUB6.SeedSide
open QatlibOpenQuestions.MUB6.SeedAtlas.Affine QatlibOpenQuestions.MUB6.SeedAtlas.Affine.Seed0
open Neighborhood.Seed0 Neighborhood Orientation SideGram SpecifiedSides

theorem source_discriminants (p : ParameterSpace) (hp : p∈domain) :
    19<strictR (sourcePhase (fun i => p i)) ∧ 19<strictR (swapSeed (sourcePhase (fun i => p i))) := by
  have le : ‖p‖≤(originalRadius:ℝ) := by simpa [domain,Metric.mem_closedBall] using hp
  have norm : Real.sqrt (∑ i, (p i)^2)≤(originalRadius:ℝ) := by
    simpa only [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs] using le
  have src:=full_source_ellipsoid (fun i => p i) norm
  have unit (i) : Complex.normSq (sourcePhase (fun i => p i) i)=1 := by
    simp [sourcePhase,Complex.normSq_eq_norm_sq]
  exact ⟨src,by rw [strict_transpose _ unit]; exact src⟩

theorem full_seed0_orientation (horizontalBranch verticalBranch : ParameterSpace→Space)
    (hc : ContinuousOn horizontalBranch domain) (vc : ContinuousOn verticalBranch domain)
    (he : ∀ p∈domain, equations (physicalSeed (fun i => p i)) (horizontalBranch p)=0)
    (ve : ∀ p∈domain, equations (transposeSeed (physicalSeed (fun i => p i))) (verticalBranch p)=0)
    (h0 : horizontalBranch 0 ∈ closedBall (rationalPoint Center.Seed0.horizontalCenter) Center.Seed0.horizontal.ε)
    (v0 : verticalBranch 0 ∈ closedBall (rationalPoint Center.Seed0.verticalCenter) Center.Seed0.vertical.ε) :
    ∀ p∈domain, 2<(signature (B (horizontalBranch p))).im ∧ (signature (B (verticalBranch p))).im < -2 :=
  orientation_of_bound horizontalBranch verticalBranch (fun p hp => (source_discriminants p hp).1) hc vc he ve h0 v0

theorem full_seed0_published_signs (horizontalBranch verticalBranch : ParameterSpace→Space)
    (hc : ContinuousOn horizontalBranch domain) (vc : ContinuousOn verticalBranch domain)
    (he : ∀ p∈domain, equations (physicalSeed (fun i => p i)) (horizontalBranch p)=0)
    (ve : ∀ p∈domain, equations (transposeSeed (physicalSeed (fun i => p i))) (verticalBranch p)=0)
    (h0 : horizontalBranch 0 ∈ closedBall (rationalPoint Center.Seed0.horizontalCenter) Center.Seed0.horizontal.ε)
    (v0 : verticalBranch 0 ∈ closedBall (rationalPoint Center.Seed0.verticalCenter) Center.Seed0.vertical.ε) :
    ∀ p∈domain, 2<(sourcePsi (B (horizontalBranch p))).im ∧ (sourcePsi (C (verticalBranch p))).im < -2 := by
  intro p hp
  rw [sourcePsi_horizontal,sourcePsi_vertical]
  exact full_seed0_orientation horizontalBranch verticalBranch hc vc he ve h0 v0 p hp

end QatlibOpenQuestions.MUB6.SeedAtlas.SignatureContinuation
