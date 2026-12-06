import MUB6Joint.Mixed.RoundedT0Winding
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.AffineCaps.RoundedT0Winding.Original
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

/-- Source values independently obtained from the original cap and its transfer group. -/
structure Ref where
  seed : Nat
  capIndex : Nat
  group : Nat
  target : Nat
  winding : Fin 4 → ℤ
  cap : Cap
  sourceChart : RationalChart
  targetChart : RationalChart
  lowerMap : Fin 4 → Fin 5 → ℚ
  upperMap : Fin 4 → Fin 5 → ℚ

structure SourceBinding (r : Row) (p : Ref) : Prop where
  source_id : r.geometry.seed = p.seed
  cap_id : r.capIndex = p.capIndex
  group_id : r.geometry.group = p.group
  target_id : r.geometry.target = p.target
  winding : r.geometry.winding = p.winding
  cap : r.physicalCap = p.cap
  src : r.geometry.sourceChart = p.sourceChart
  dst : r.geometry.targetChart = p.targetChart
  lower : r.geometry.lowerMap = p.lowerMap
  upper : r.geometry.upperMap = p.upperMap

/-- Package the original locator, including both physical model charts, for the global T0 consumer. -/
noncomputable def SourceBinding.bound {r : Row} {p : Ref} (h : SourceBinding r p)
    (hg : r.geometry.Check) (hc : r.Check) {σ : Type} (S : σ → Mixed.SeedBallCert)
    (ids : σ → Nat) (j l : σ) (hs : ids j = p.seed) (ht : ids l = p.target)
    (src : ChartMatches (S j) p.sourceChart) (dst : ChartMatches (S l) p.targetChart) :
    BoundT0 S ids j p.capIndex p.group p.cap where
  target := l
  entry := r.charted
  valid := r.valid hg hc
  named := by rw [← h.cap]; exact r.named hc
  source_id := h.source_id.trans hs.symm
  cap_id := h.cap_id
  group_id := h.group_id
  target_id := h.target_id.trans ht.symm
  source_chart := by change ChartMatches (S j) r.geometry.sourceChart; rw [h.src]; exact src
  target_chart := by change ChartMatches (S l) r.geometry.targetChart; rw [h.dst]; exact dst

/-- The conclusion retains the target seed, the four signed winding entries and the original cap hit. -/
theorem SourceBinding.semantic {r : Row} {p : Ref} (h : SourceBinding r p)
    (hg : r.geometry.Check) (hc : r.Check) {σ ιr ιe : Type} (S : σ → Mixed.SeedBallCert)
    (A : ιr → RecordCert) (E : ιe → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (ids : σ → Nat) (j l : σ) (hs : ids j = p.seed) (ht : ids l = p.target)
    (src : ChartMatches (S j) p.sourceChart) (dst : ChartMatches (S l) p.targetChart)
    (w : Fin 4 → ℝ) (sphere : wnorm w = (S j).r) (hit : p.cap.Hits (S j).r w) :
    SeedTargetEHolds S A E j (.seed (.t0 l p.winding)) w := by
  let b := h.bound hg hc S ids j l hs ht src dst
  have out := b.transfer A E w sphere hit
  change SeedTargetEHolds S A E j (.seed (.t0 l r.geometry.winding)) w at out
  rw [h.winding] at out
  exact out

/-- A row accompanied by its physical source data and original kernel checks. -/
structure VerifiedOriginal where
  r : Row
  p : Ref
  bound : SourceBinding r p
  geom : r.geometry.Check
  valid : r.Check
  nonzero : ∃ k, p.winding k ≠ 0

#print axioms SourceBinding.bound
#print axioms SourceBinding.semantic
run_cmd do
  for n in [``SourceBinding.bound, ``SourceBinding.semantic] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.AffineCaps.RoundedT0Winding.Original
