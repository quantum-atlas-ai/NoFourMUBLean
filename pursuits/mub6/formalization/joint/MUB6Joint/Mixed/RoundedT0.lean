import MUB6Joint.Mixed.CompactT0
import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineApproxGram
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.AffineCaps.CompactT0
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas

structure RoundedRow where
  row : Row
  δ : ℚ

def RoundedRow.Check (t : RoundedRow) : Prop :=
  let a := t.row
  a.sourceChart.orientation = a.targetChart.orientation ∧
  0 < a.sourceChart.radius ∧ 0 < a.targetChart.radius ∧
  (∀ i j, a.targetChart.column a.targetMap i j =
    if h : j.val<4 then a.sourceChart.radius*a.sourceChart.frame i ⟨j.val,h⟩
    else a.sourceChart.center i-a.targetChart.center i) ∧
  ApproxGramCheck a.targetMap a.factorRows a.pivots a.normal a.m a.lam a.s t.δ ∧
  0 < a.physicalCap.den ∧
  (∀ i : Fin 4, a.normal i.castSucc =
    ![(a.physicalCap.a:ℚ),a.physicalCap.b,a.physicalCap.c,a.physicalCap.d] i) ∧
  -(a.normal 4)*a.physicalCap.den=a.physicalCap.num

instance (t : RoundedRow) : Decidable t.Check := by
  unfold RoundedRow.Check
  infer_instance

theorem RoundedRow.valid (t : RoundedRow) (ok : t.Check) : t.row.charted.Valid := by
  let a := t.row
  obtain ⟨ori,rs,rt,geom,gram,_,_,_⟩ := ok
  refine ⟨ori,rs,rt,?_,?_⟩
  · intro i j
    have cast := congrArg (fun q:ℚ=>(q:ℝ)) (geom i j)
    by_cases hj : j.val<4
    · simpa [Row.charted,ChartedEntry.sourceColumn,hj,Rat.cast_mul] using cast
    · simpa [Row.charted,ChartedEntry.sourceColumn,hj,Rat.cast_sub] using cast
  · intro z hz hone hit
    change 0≤∑ i,(a.normal i:ℝ)*z i at hit
    have bound := transfer_of_approx_rat _ _ _ _ _ _ _ _ gram z hz hone hit
    simpa [a,Row.charted,ChartedEntry.asEntry] using bound

theorem RoundedRow.named (t : RoundedRow) (ok : t.Check) : NamesCap t.row.charted t.row.physicalCap := by
  exact ⟨ok.2.2.2.2.2.1,ok.2.2.2.2.2.2.1,ok.2.2.2.2.2.2.2⟩

noncomputable def RoundedRow.verified (t : RoundedRow) (ok : t.Check) :
    {p : ChartedEntry × Cap // p.1.Valid ∧ NamesCap p.1 p.2} :=
  ⟨(t.row.charted,t.row.physicalCap),t.valid ok,t.named ok⟩

#print axioms RoundedRow.valid
#print axioms RoundedRow.named
run_cmd do
  for n in [``RoundedRow.valid,``RoundedRow.named] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.CompactT0
