import MUB6Joint.PilotBox.SecondBinding2598
import MUB6Joint.PilotBox.Seed2598
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.SecondBinding2598
open Metric TangentArithmetic
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig.Record2598 PublishedFlat.Physical
open DirectDifference (centerProducts)
open GramVariation (delta)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (projected)
open MatchedPhaseError (quadratic tangent)
open SourceChartCoordinates (quadraticColumn)

/-- The second projected residual bound applies to the physical matrix
at the original two side roots of seed 2598. -/
theorem at_roots (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε)
    (p : Parameters) :
    let H := whole (rationalPoint horizontalTheta) h v
    ‖projected (TangentDefect.leftMatrix TangentArithmetic.Seed2598.inverse) (centerProducts H)
      (delta (tangent TangentControl2598.phaseFrame p))
      (delta (quadratic (quadraticColumn QuadraticFrameNorm.columns2598) p)) 2 0‖ ≤
        (1/32768 : ℝ)*‖p‖^2 :=
  bound _ (Seed2598.physical h v hh hv) p

#print axioms at_roots
run_cmd do
  for ax in ← Lean.collectAxioms ``at_roots do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SecondBinding2598
