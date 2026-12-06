import MUB6Joint.Mixed.PhysicalAffineCap
import MUB6Joint.Mixed.EdgeXAtlas
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.AffineCaps

open Matrix Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas

/-- The actual ball uses the same original chart inputs as the finite cap
certificate. This records both the orientation as an integer unit and all
physical coordinates, without replacing the C1 or exclusion fields. -/
structure ChartMatches (S : Mixed.SeedBallCert) (c : RationalChart) : Prop where
  center : ∀ i, S.theta0 i = (c.center i : ℝ)
  frame : ∀ i j, S.Mth i j = (c.frame i j : ℝ)
  radius : S.r = (c.radius : ℝ)
  orientation : (S.o : ℤ) = c.orientation

/-- Bind the original T0 affine row to the actual two seed balls. The
conclusion is precisely the semantic transfer consumed by the global atlas,
not merely an affine coordinate inequality. -/
theorem physical_t0_of_charted {σ ιr ιe : Type}
    (S : σ → Mixed.SeedBallCert) (A : ιr → RecordCert)
    (E : ιe → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (j l : σ) (a : ChartedEntry) (c : Cap)
    (valid : a.Valid) (named : NamesCap a c)
    (source : ChartMatches (S j) a.sourceChart)
    (target : ChartMatches (S l) a.targetChart)
    (w : Fin 4 → ℝ) (sphere : wnorm w = (S j).r)
    (hit : c.Hits (S j).r w) :
    SeedTargetEHolds S A E j (.seed (.t0 l a.winding)) w := by
  have sphere' : Real.sqrt (∑ i, w i^2) = (a.sourceChart.radius : ℝ) := by
    simpa only [wnorm,source.radius] using sphere
  have hit' : c.Hits (a.sourceChart.radius : ℝ) w := by
    simpa only [source.radius] using hit
  obtain ⟨u,hu,hcoord⟩ := physical_interior valid named sphere' hit'
  have ho : (S l).o = (S j).o := by
    apply Units.ext
    rw [target.orientation,source.orientation,valid.1]
  change (S l).o = (S j).o ∧
    ∃ w', wnorm w' < (S l).r ∧
      (S l).θ w' = (S j).θ w + (2*Real.pi) • fun i => (a.winding i:ℝ)
  refine ⟨ho,u,?_,?_⟩
  · simpa only [wnorm,target.radius] using hu
  · funext i
    simp only [Mixed.SeedBallCert.θ,Pi.add_apply,Matrix.mulVec,dotProduct,
      Pi.smul_apply,smul_eq_mul,source.center,source.frame,target.center,target.frame]
    exact hcoord i

/-- A reusable source index and cap locator binding for T0. The group
number is the original release index, not a compacted index. -/
structure BoundT0 {σ : Type} (S : σ → Mixed.SeedBallCert)
    (ids : σ → Nat) (j : σ) (capIndex groupIndex : Nat) (c : Cap) where
  target : σ
  entry : ChartedEntry
  valid : entry.Valid
  named : NamesCap entry c
  source_id : entry.seed = ids j
  cap_id : entry.cap = capIndex
  group_id : entry.group = groupIndex
  target_id : entry.target = ids target
  source_chart : ChartMatches (S j) entry.sourceChart
  target_chart : ChartMatches (S target) entry.targetChart

/-- Every point of the actual named cap transfers to the same named target.
No local-exclusion or geometric boundary premise is manufactured. -/
theorem BoundT0.transfer {σ ιr ιe : Type}
    {S : σ → Mixed.SeedBallCert} {ids : σ → Nat} {j : σ}
    {capIndex groupIndex : Nat} {c : Cap}
    (b : BoundT0 S ids j capIndex groupIndex c)
    (A : ιr → RecordCert) (E : ιe → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (w : Fin 4 → ℝ) (sphere : wnorm w = (S j).r)
    (hit : c.Hits (S j).r w) :
    SeedTargetEHolds S A E j (.seed (.t0 b.target b.entry.winding)) w :=
  physical_t0_of_charted S A E j b.target b.entry c b.valid b.named b.source_chart b.target_chart w sphere hit

/-- A consumer with an already named original tag. This is useful in a
mixed boundary cover; neither the coverage nor the catalog equality is inferred
from the geometry of a single cap. -/
theorem BoundT0.transfer_named {σ ιr ιe : Type}
    {S : σ → Mixed.SeedBallCert} {ids : σ → Nat} {j : σ}
    {capIndex groupIndex : Nat} {c : Cap}
    (b : BoundT0 S ids j capIndex groupIndex c)
    (A : ιr → RecordCert) (E : ιe → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (tg : SeedTargetE σ ιr ιe)
    (tag : tg = .seed (.t0 b.target b.entry.winding))
    (w : Fin 4 → ℝ) (sphere : wnorm w = (S j).r)
    (hit : c.Hits (S j).r w) :
    SeedTargetEHolds S A E j tg w := by
  rw [tag]
  exact b.transfer A E w sphere hit

#print axioms physical_t0_of_charted
#print axioms BoundT0.transfer
run_cmd do
  for d in [``physical_t0_of_charted,``BoundT0.transfer,``BoundT0.transfer_named] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps
