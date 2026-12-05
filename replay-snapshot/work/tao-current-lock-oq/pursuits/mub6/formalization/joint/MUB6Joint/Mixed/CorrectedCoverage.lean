import MUB6Joint.Mixed.Group00Coverage
import MUB6Joint.SideSigns.CorrectedCharts
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.Pilot
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open NoFourMUBs.Step2 NoFourMUBs.Step2Topology NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibDev.OpenQuestions.MUB6
open SourceChartCoordinates GramContinuation MatchedChart
open MUB6Joint.PilotBox.Envelope
open MUB6Joint.SideSigns.Pilot (from_corrected physicalFrame)

/-- The actual four parameter charts with corrected physical Gram on their complete original balls. -/
abbrev CorrectedFamily : Prop :=
  ∀ i : Fin 4, ∃ (limits : WholeBall.Bounds) (q : Phase) (a : TangentNormal) (b : QuadraticNormal),
    limits.r = (Group00.records.get i).2.val.radius ∧
    limits.budget = (Group00.records.get i).2.val.normal ∧
    Corrected limits q (fun j => ((MUB6Joint.MixedFourier.Pilot.chart i).theta j : ℝ)) ((Rat.castHom ℝ).mapMatrix (MUB6Joint.MixedFourier.Pilot.chart i).frame) a b
      (NormalGram.lift (Group00.records.get i).2.val.phases) (physicalFrame (Group00.records.get i).2.val)

/-- Recover the atlas field C1 at every original Group00 chart. -/
theorem corrected_c1 (h : CorrectedFamily) (i : Fin 4) : MatchedChart i := by
  obtain ⟨limits,q,a,b,r,budget,correction⟩ := h i
  exact from_corrected i limits r budget q a b correction

/-- The global maximum proof consumes the corrected Group00 phases at their original indices. -/
theorem greatest_of_corrected (x : XExclusion (7/40)) (h : CorrectedFamily)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (rows x (corrected_c1 h) other) Mixed.noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (rows x (corrected_c1 h) other) Mixed.noRecords E e))
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 :=
  greatest x (corrected_c1 h) other E hs he tao

#print axioms greatest_of_corrected
run_cmd do
  for ax in ← Lean.collectAxioms ``greatest_of_corrected do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.Pilot
