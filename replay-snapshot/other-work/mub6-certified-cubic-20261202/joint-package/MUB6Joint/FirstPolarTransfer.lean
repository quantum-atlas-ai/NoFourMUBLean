import MUB6Joint.PolarTransfers
import Lean.Util.CollectAxioms

/-! The first cap of seed zero transfers to the original seed-eleven chart. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.FirstPolarTransfer
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.EdgeX
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open MUB6Joint.PolarTransfers

noncomputable def row0cap0 : ChartedEntry :=
  ⟨0, 0, 9, 11, (fun _ => 0), FirstCap.normal,
   ⟨FirstCap.sourceCenter, FirstCap.sourceFrame, FirstCap.sourceRadius, 1⟩,
   ⟨FirstCap.targetCenter, FirstCap.targetFrame, FirstCap.targetRadius, 1⟩,
   FirstCap.targetMap, FirstCap.targetMap, 0⟩

theorem row0cap0_valid : row0cap0.Valid := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro i j
    have h := congrArg (fun v : ℚ => (v : ℝ)) (FirstCap.frame_eq i j)
    by_cases hdim : j.val < 4 <;> simpa [row0cap0, ChartedEntry.sourceColumn,
      RationalChart.column, hdim] using h
  · intro z hz h1 hc
    simpa [row0cap0, ChartedEntry.asEntry] using FirstCap.maps_inside z hz h1 hc

/-- The published integer normal and exact dyadic height of the zeroth cap. -/
def cap : Cap := ⟨264006454,704869596,249420386,723996146,164746045037409,262144⟩

private theorem matching : CapMatch row0cap0 cap := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- With the specified source and target chart data, cap zero satisfies the released T0 boundary proposition. -/
theorem transfers {ι κ : Type} (S : Fin 2775 → SeedBallCert) (A : ι → RecordCert)
    (E : κ → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (source : ChartMatch row0cap0.sourceChart (S 0)) (target : ChartMatch row0cap0.targetChart (S 11))
    (w : Fin 4 → ℝ) (hc : cap.Hits (S 0).r w) (hw : wnorm w = (S 0).r) :
    SeedTargetEHolds S A E 0 (.seed (.t0 11 (fun _ => 0))) w :=
  same_corner S A E 0 11 row0cap0 cap row0cap0_valid source target matching w hc hw

#print axioms transfers
run_cmd do
  for ax in ← Lean.collectAxioms ``transfers do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.FirstPolarTransfer
