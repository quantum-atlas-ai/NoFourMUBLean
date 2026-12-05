import MUB6Joint.Mixed.ChartT0
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.AffineCaps
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas (Cap)
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX

/-- Equality of a released rational endpoint and the stored parameter chart. -/
structure EndpointData (row : SourceRow) (chart : RationalChart) : Prop where
  radius : row.entry.2.val.radius = chart.radius
  center : ∀ i, row.theta i = chart.center i
  frame : ∀ i j, row.frame i j = chart.frame i j
  orient : (row.orient : ℤ) = chart.orientation

/-- The exact cap check and both bindings to the released endpoint charts. -/
structure CheckedT0 (source target : SourceRow) (cap : Cap) (transfer : ChartedEntry) : Prop where
  valid : transfer.Valid
  named : NamesCap transfer cap
  source : EndpointData source transfer.sourceChart
  target : EndpointData target transfer.targetChart

/-- The named cap transfers between its two installed local certificates. -/
theorem CheckedT0.holds {σ : Type} {S : σ → Mixed.SeedBallCert}
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    {src dst : σ} {source target : SourceRow} {cap : Cap} {transfer : ChartedEntry}
    (ready : CheckedT0 source target cap transfer)
    (sx : source.AffineExclusion) (dx : target.AffineExclusion)
    (sm : source.Matched) (dm : target.Matched)
    (hs : S src = source.ofAffine sx sm) (hd : S dst = target.ofAffine dx dm)
    {w : Fin 4 → ℝ} (sphere : wnorm w = (S src).r) (hit : cap.Hits (S src).r w) :
    SeedTargetEHolds S Mixed.noRecords E src (.seed (.t0 dst transfer.winding)) w := by
  apply t0_holds S E ready.valid ready.named ?_ ?_ sphere hit
  · rw [hs]
    exact realizes_affine _ source sx sm ready.source.radius ready.source.center
      ready.source.frame ready.source.orient
  · rw [hd]
    exact realizes_affine _ target dx dm ready.target.radius ready.target.center
      ready.target.frame ready.target.orient

#print axioms CheckedT0.holds
run_cmd do
  for ax in ← Lean.collectAxioms ``CheckedT0.holds do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.AffineCaps
