import MUB6Joint.PilotBox.Envelope
import MUB6Joint.PilotBox.Gauge2346
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Envelope
open Metric QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Trig.Record2346 GramContinuation MatchedChart SourceChartCoordinates PublishedProjection
open MUB6Joint.MixedFourier.Group00Scalars MUB6Joint.MixedFourier.PilotGerms

/-- Actual original center and frame, with continuation conditional only on the remaining four uniform estimates. -/
theorem seed2346 (conv : RowConvention) (m : SeedMatrix) :
    ∃ q : Phase, ∀ (w : Weights) (a : TangentNormal) (b : QuadraticNormal),
      Estimates (calibrated bound2346) conv w q m a b (directions Group00.seed2346) →
      Corrected (calibrated bound2346) q (rationalPoint horizontalTheta) m a b
        (NormalGram.lift Group00.seed2346.phases) (directions Group00.seed2346) := by
  apply continue_germ Group00.seed2346 (calibrated bound2346) conv _ physical2346 _ m
  · apply SourceEnclosure.enclosure_of_frame_le _ margin2346.1
    exact (Rat.cast_le (K := ℝ)).mpr (by norm_num [calibrated, NormalBasis.frameBound, bound2346])
  · intro h v hh hv
    simpa only [calibrated,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using
      MUB6Joint.PilotBox.Seed2346.center_gauge h v hh hv

#print axioms seed2346
run_cmd do
  for ax in ← Lean.collectAxioms ``seed2346 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.Envelope
