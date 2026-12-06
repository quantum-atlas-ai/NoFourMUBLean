import MUB6Joint.Mixed.RoundedLeadingT1
import MUB6Joint.Mixed.PhysicalT0Semantic
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.AffineCaps.RoundedT0Winding
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas
open MUB6Joint.MixedFourier.AffineCaps.LeadingT1 (piLower piUpper piWeight pi_interval GramWitness)

/-- A same-corner T0 group, with the original oriented charts and winding.
Unlike leading T1, no matrix operation or leading-corner permutation enters. -/
structure Geometry where
  seed : Nat
  group : Nat
  target : Nat
  winding : Fin 4 → ℤ
  sourceChart : RationalChart
  targetChart : RationalChart
  lowerMap : Fin 4 → Fin 5 → ℚ
  upperMap : Fin 4 → Fin 5 → ℚ

def Geometry.sourceAt (g : Geometry) (p : ℚ) (i : Fin 4) (j : Fin 5) : ℚ :=
  if h : j.val < 4 then g.sourceChart.radius*g.sourceChart.frame i ⟨j.val,h⟩
  else g.sourceChart.center i-g.targetChart.center i+2*p*(g.winding i:ℚ)

def Geometry.Check (g : Geometry) : Prop :=
  g.sourceChart.orientation=g.targetChart.orientation ∧
  0<g.sourceChart.radius ∧ 0<g.targetChart.radius ∧
  (∀ i j, g.targetChart.column g.lowerMap i j=g.sourceAt piLower i j) ∧
  (∀ i j, g.targetChart.column g.upperMap i j=g.sourceAt piUpper i j)
instance (g : Geometry) : Decidable g.Check := by unfold Geometry.Check; infer_instance

structure Row where
  geometry : Geometry
  capIndex : Nat
  physicalCap : Cap
  lower : GramWitness
  upper : GramWitness

def Row.normal (r : Row) : Fin 5 → ℚ :=
  ![(r.physicalCap.a:ℚ),r.physicalCap.b,r.physicalCap.c,r.physicalCap.d,
    -(r.physicalCap.num:ℚ)/(r.physicalCap.den:ℚ)]
noncomputable def Row.charted (r : Row) : ChartedEntry :=
  let g := r.geometry
  ⟨g.seed,r.capIndex,g.group,g.target,g.winding,r.normal,g.sourceChart,g.targetChart,
    g.lowerMap,g.upperMap,piWeight⟩
def Row.CapCheck (r : Row) : Prop :=
  0 < r.physicalCap.den ∧
  (∀ i : Fin 4, r.normal i.castSucc = ![(r.physicalCap.a:ℚ),r.physicalCap.b,r.physicalCap.c,r.physicalCap.d] i) ∧
  -(r.normal 4)*r.physicalCap.den = r.physicalCap.num
instance (r : Row) : Decidable r.CapCheck := by unfold Row.CapCheck; infer_instance

def Row.Check (r : Row) : Prop :=
  r.CapCheck ∧ r.lower.Check r.geometry.lowerMap r.normal ∧ r.upper.Check r.geometry.upperMap r.normal
instance (r : Row) : Decidable r.Check := by unfold Row.Check; infer_instance

theorem Row.named (r : Row) (h : r.Check) : NamesCap r.charted r.physicalCap := h.1

theorem Row.valid (r : Row) (geometry : r.geometry.Check) (checked : r.Check) : r.charted.Valid := by
  let g := r.geometry
  obtain ⟨ori,rs,rt,lo,hi⟩ := geometry
  refine ⟨ori,rs,rt,?_,?_⟩
  · intro i j
    have hl := congrArg (fun t : ℚ => (t : ℝ)) (lo i j)
    have hu := congrArg (fun t : ℚ => (t : ℝ)) (hi i j)
    change (1-piWeight)*(g.targetChart.column g.lowerMap i j : ℝ) +
      piWeight*(g.targetChart.column g.upperMap i j : ℝ) = r.charted.sourceColumn i j
    rw [hl,hu]
    by_cases hj : j.val < 4
    · simp only [Geometry.sourceAt, ChartedEntry.sourceColumn, Row.charted, hj, dite_true]
      ring
    · simp only [Geometry.sourceAt, ChartedEntry.sourceColumn, Row.charted, hj, dite_false,
        Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_intCast]
      rw [←pi_interval.2]
      ring
  · intro z hz hone hcap
    change 0 ≤ ∑ i, (r.normal i : ℝ)*z i at hcap
    exact interpolate_inside _ _ pi_interval.1.1 pi_interval.1.2
      (transfer_of_approx_rat _ _ _ _ _ _ _ _ checked.2.1 z hz hone hcap)
      (transfer_of_approx_rat _ _ _ _ _ _ _ _ checked.2.2 z hz hone hcap)

/-- Actual T0 chart transfer with the original nonzero integer winding. -/
theorem Row.transfer {σ ιr ιe : Type} (r : Row) (g : r.geometry.Check) (h : r.Check)
    (S : σ → Mixed.SeedBallCert) (A : ιr → RecordCert)
    (E : ιe → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert) (j l : σ)
    (source : ChartMatches (S j) r.geometry.sourceChart)
    (target : ChartMatches (S l) r.geometry.targetChart)
    (w : Fin 4 → ℝ) (sphere : wnorm w = (S j).r) (hit : r.physicalCap.Hits (S j).r w) :
    SeedTargetEHolds S A E j (.seed (.t0 l r.geometry.winding)) w :=
  physical_t0_of_charted S A E j l r.charted r.physicalCap (r.valid g h) (r.named h) source target w sphere hit

#print axioms Row.transfer
run_cmd do
  for d in [``Row.valid,``Row.named,``Row.transfer] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.AffineCaps.RoundedT0Winding
