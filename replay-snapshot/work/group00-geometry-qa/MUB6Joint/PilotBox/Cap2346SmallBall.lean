import MUB6Joint.PilotBox.FrobeniusPhysicalBall2346
import MUB6Joint.PilotBox.Cap2346SmallBudget

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346SmallBall
open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation (Phase phaseMatrix6)
open MatchedChart (projectionWith)
open MatchedPhaseError (flatten tangent quadratic normal_bound)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal projected)
open ProjectedGram (centerWeights)
open GramVariation (delta)
open DirectDifference (centerProducts normalLift)
open NormalBasis (normalColumn frameBound horizontal)
open SourceChartCoordinates (quadraticColumn)
open QuadraticRayJacobian (normalWeight)

open FrobeniusPhysicalBall2346 (w u h CenterJets normalJet)

/-- The same phase chart uses the smaller normal radius for cap 1. -/
abbrev limits := Cap2346SmallBudget.limits

private noncomputable def uMax : ℝ := 1+1/10^8
private noncomputable def qMax : ℝ := (frameBound : ℝ)*(990943/65536)
private abbrev cap : ℝ := (frameBound : ℝ)
private noncomputable def mixedMax : ℝ := 1387377/65536
private noncomputable def secondMax : ℝ := 1681855/8192

private theorem slope (d : Parameters) (hd : ‖d‖ ≤ 1) : ‖flatten (tangent u d)‖ ≤ uMax := by
  refine (TangentControl2346.phase_norm d).trans ?_
  simpa only [mul_one,uMax] using mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 1+1/10^8)

private theorem curvature (d : Parameters) (hd : ‖d‖ ≤ 1) : ‖flatten (quadratic h d)‖ ≤ qMax := by
  refine (QuadraticFrameNorm.phase_quad2346 d).trans ?_
  have cap0 : (0:ℝ) ≤ qMax := by norm_num [qMax,frameBound]
  have pow : ‖d‖^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hd 2
  simpa only [mul_one,qMax] using mul_le_mul_of_nonneg_left pow cap0

private theorem rate_formula :
    let r := (limits.r:ℝ)
    let tau := (limits.tau:ℝ)
    let s := uMax+r*qMax
    (1/2048:ℝ)+mixedMax*r+secondMax*r^2/2+16*cap*(7*s^3+15*s*qMax)*r^3/6+56*cap^2*tau =
      (limits.rate:ℝ) := by
  have hr : Cap2346SmallBudget.entry.r ≠ 0 := by decide +kernel
  change _ = ((QuadraticScalars.ofDirect Cap2346SmallBudget.entry).rate:ℝ)
  rw [(QuadraticScalars.direct _ hr).1]
  norm_num [limits,Cap2346SmallBudget.limits,QuadraticScalars.ofDirect,Cap2346SmallBudget.entry,FrobeniusBudget.update,
    QuadraticNumeric.seed2346,uMax,qMax,cap,frameBound,mixedMax,secondMax]

/-- Apply the checked center matrices to the same genuine center, obtaining both uniform
estimates required by continuation on the published closed ball. -/
theorem estimates (H : Matrix (Fin 6) (Fin 6) ℂ) (q : Phase)
    (base : H = phaseMatrix6 q) (first : ∀ i, H i 0=1) (phys : FourierPilot.Physical H) (jet : CenterJets H) :
    (∀ p ∈ closedBall 0 (limits.r:ℝ), ∀ z ∈ closedBall 0 (limits.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (projectionWith .direct w (horizontal q) u h) (p,z) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (limits.rate:ℝ)) ∧
    (∀ p ∈ closedBall 0 (limits.r:ℝ), ‖projectionWith .direct w (horizontal q) u h (p,0)‖ ≤ (limits.residual:ℝ)) := by
  have unit := PhysicalTaylorOrigin.unit_le H q base first phys.1
  have wgt := PhysicalTaylorOrigin.weights H q base first
  have nw : ∀ x : EuclideanSpace ℝ (Fin 30), ‖Matrix.toEuclideanLin w x‖ ≤ 16*‖x‖ := TangentControl2346.projection
  have j : TubeJacobianRate.CenterBounds w (horizontal q) u h (1/2048) mixedMax secondMax := by
    constructor
    · intro d v hd
      simpa only [wgt,normalJet] using jet.normal0 d v hd
    · intro d v hd
      simpa only [wgt,normalJet] using jet.normal1 d v hd
    · intro d v hd
      simpa only [wgt,normalJet] using jet.normal2 d v hd
  have u0 : 0 ≤ uMax := by norm_num [uMax]
  have q0 : 0 ≤ qMax := by norm_num [qMax,frameBound]
  have cap0 : 0 ≤ cap := by norm_num [frameBound]
  constructor
  · intro p hp z hz
    have bound := TubeJacobianRate.norm_le w (horizontal q) u h (limits.r:ℝ) (limits.tau:ℝ) uMax qMax cap
      (1/2048) mixedMax secondMax u0 q0 cap0 (by norm_num) (by norm_num [mixedMax]) (by norm_num [secondMax])
      nw unit slope curvature normal_bound j p hp z hz
    exact bound.trans_eq rate_formula
  · exact (FrobeniusPhysicalBall2346.estimates H q base first phys jet).2

#print axioms estimates
run_cmd do
  for ax in ← Lean.collectAxioms ``estimates do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346SmallBall
