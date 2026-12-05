import MUB6Joint.PilotBox.Envelope
import MUB6Joint.PilotBox.Gauge2569
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Envelope
open Metric QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Trig.Record2569 GramContinuation MatchedChart SourceChartCoordinates PublishedProjection
open MUB6Joint.MixedFourier.Group00Scalars MUB6Joint.MixedFourier.PilotGerms

/-- Actual original center and frame, with continuation conditional only on the remaining four uniform estimates. -/
theorem seed2569 (conv : RowConvention) (m : SeedMatrix) :
    ∃ q : Phase, ∀ (w : Weights) (a : TangentNormal) (b : QuadraticNormal),
      Estimates (calibrated bound2569) conv w q m a b (directions Group00.seed2569) →
      Corrected (calibrated bound2569) q (rationalPoint horizontalTheta) m a b
        (NormalGram.lift Group00.seed2569.phases) (directions Group00.seed2569) := by
  apply continue_germ Group00.seed2569 (calibrated bound2569) conv _ physical2569 _ m
  · apply SourceEnclosure.enclosure_of_frame_le _ margin2569.1
    exact (Rat.cast_le (K := ℝ)).mpr (by norm_num [calibrated, NormalBasis.frameBound, bound2569])
  · intro h v hh hv
    simpa only [calibrated,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using
      MUB6Joint.PilotBox.Seed2569.center_gauge h v hh hv

#print axioms seed2569
run_cmd do
  for ax in ← Lean.collectAxioms ``seed2569 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.Envelope
