import MUB6Joint.Mixed.PhysicalAffineCap
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.AffineCaps.CompactT0
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas

/-- Entire rational witness for a published zero-winding transfer. The physical
cap and geometry are separate fields, bound by the finite check. -/
structure Row where
  seed : ℕ
  capIndex : ℕ
  group : ℕ
  target : ℕ
  sourceChart : RationalChart
  targetChart : RationalChart
  physicalCap : Cap
  normal : Fin 5 → ℚ
  targetMap : Fin 4 → Fin 5 → ℚ
  factorRows : Fin 5 → Fin 5 → ℚ
  pivots : Fin 5 → ℚ
  m : ℚ
  lam : ℚ
  s : ℚ

noncomputable def Row.charted (a : Row) : ChartedEntry :=
  ⟨a.seed,a.capIndex,a.group,a.target,fun _ => 0,a.normal,a.sourceChart,a.targetChart,
    a.targetMap,a.targetMap,0⟩

/-- All obligations reduce to exact rational/integer comparisons. -/
def Row.Check (a : Row) : Prop :=
  a.sourceChart.orientation = a.targetChart.orientation ∧
  0 < a.sourceChart.radius ∧ 0 < a.targetChart.radius ∧
  (∀ i j, a.targetChart.column a.targetMap i j =
    if h : j.val < 4 then a.sourceChart.radius * a.sourceChart.frame i ⟨j.val,h⟩
    else a.sourceChart.center i-a.targetChart.center i) ∧
  GramCheck a.targetMap a.factorRows a.pivots a.normal a.m a.lam a.s ∧
  0 < a.physicalCap.den ∧
  (∀ i : Fin 4, a.normal i.castSucc =
    ![(a.physicalCap.a : ℚ),a.physicalCap.b,a.physicalCap.c,a.physicalCap.d] i) ∧
  -(a.normal 4) * a.physicalCap.den = a.physicalCap.num

instance (a : Row) : Decidable a.Check := by
  unfold Row.Check
  infer_instance

/-- One proof handles every exact finite row, with unchanged chart and cap. -/
theorem Row.valid (a : Row) (ok : a.Check) : a.charted.Valid := by
  obtain ⟨ori,rs,rt,geom,gram,_,_,_⟩ := ok
  refine ⟨ori,rs,rt,?_,?_⟩
  · intro i j
    have cast := congrArg (fun q : ℚ => (q : ℝ)) (geom i j)
    by_cases hj : j.val < 4
    · simpa [Row.charted,ChartedEntry.sourceColumn,hj,Rat.cast_mul] using cast
    · simpa [Row.charted,ChartedEntry.sourceColumn,hj,Rat.cast_sub] using cast
  · intro z hz hone hit
    change 0 ≤ ∑ i, (a.normal i:ℝ)*z i at hit
    have bound := transfer_of_rat _ _ _ _ _ _ _ gram z hz hone hit
    simpa [Row.charted,ChartedEntry.asEntry] using bound

theorem Row.named (a : Row) (ok : a.Check) : NamesCap a.charted a.physicalCap := by
  exact ⟨ok.2.2.2.2.2.1,ok.2.2.2.2.2.2.1,ok.2.2.2.2.2.2.2⟩

noncomputable def Row.verified (a : Row) (ok : a.Check) :
    {p : ChartedEntry × Cap // p.1.Valid ∧ NamesCap p.1 p.2} :=
  ⟨(a.charted,a.physicalCap),a.valid ok,a.named ok⟩

#print axioms Row.valid
#print axioms Row.named
run_cmd do
  for n in [``Row.valid,``Row.named] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.CompactT0
