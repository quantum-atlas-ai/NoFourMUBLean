import MUB6Joint.PilotBox.PublishedCenters.Linear2649
import MUB6Joint.PilotBox.CenterProjectionJets
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2649

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center PublishedFlat.Physical Trig.Record2649
open DirectDifference (centerProducts normalLift)
open GramVariation (Phase delta)
open ProjectedPredictor (Normal projected)
open PhysicalNormalMap (Parameters)
open HigherJets (project)
open NormalBasis (normalColumn expanded xscale)
open QuadraticRayJacobian (normalWeight)
open FirstOrderGram (horizontalDirection)
open TangentArithmetic

private noncomputable abbrev projection := TangentDefect.leftMatrix TangentArithmetic.Seed2649.inverse
private abbrev correctedColumns := corrected Group01.seed2649.frame TangentArithmetic.Seed2649.frameCorners
private abbrev columnScale := correctedScale Group01.seed2649.frame

/-- The original physical side completion supplies both center jets used for continuation. -/
theorem center_jets (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε)
    (p : Parameters) (b : Phase) (n : Normal) :
    let H := whole (rationalPoint horizontalTheta) h v
    let a := horizontalDirection correctedColumns columnScale p
    ‖n - projected projection (normalWeight (centerProducts H) (normalLift normalColumn n))
      (delta a) (delta b) 0 0‖ ≤ ‖n‖ / 2048 ∧
    ‖projected projection (centerProducts H) (delta a) (delta b) 1 0‖ ≤ (1/65536 : ℝ) * ‖p‖ := by
  dsimp only
  have source := center_gram_linear h v hh hv
  constructor
  · rw [CenterProjectionJets.normal_origin, CenterProjectionJets.normal_direction, FirstOrderGram.action]
    exact source.1 n
  · rw [CenterProjectionJets.tangent_origin, FirstOrderGram.action]
    exact source.2 p

#print axioms center_jets
run_cmd do
  for ax in ← Lean.collectAxioms ``center_jets do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PublishedCenters.Seed2649
