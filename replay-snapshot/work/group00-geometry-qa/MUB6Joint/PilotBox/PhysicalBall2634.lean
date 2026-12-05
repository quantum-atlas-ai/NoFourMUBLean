import MUB6Joint.PilotBox.DirectRateBudget
import MUB6Joint.PilotBox.TubeJacobianRate
import MUB6Joint.PilotBox.PhysicalTaylorOrigin
import MUB6Joint.PilotBox.TangentControl2634
import MUB6Joint.PilotBox.QuadraticFrameNorm

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PhysicalBall2634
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

/-- The original left projection for seed 2634. -/
noncomputable def w := TangentDefect.leftMatrix TangentArithmetic.Seed2634.inverse

/-- The corrected first-order phase columns read from the exact chart data. -/
noncomputable def u := TangentControl2634.phaseFrame

/-- The quadratic phase columns read from the exact normal coefficients. -/
noncomputable def h := quadraticColumn QuadraticFrameNorm.columns2634

/-- The contraction parameters with the direct normal variation bound. -/
def limits := QuadraticScalars.ofDirect DirectRateBudget.check2634

private noncomputable def uMax : ℝ := 1+1/10^8
private noncomputable def qMax : ℝ := (frameBound : ℝ)*(1028361/65536)
private abbrev cap : ℝ := (frameBound : ℝ)
private noncomputable def mixedMax : ℝ := 1457715/65536
private noncomputable def secondMax : ℝ := 13513261/65536

/-- Evaluate a physical residual jet at the center of the released predictor. -/
noncomputable def residualJet (H : Matrix (Fin 6) (Fin 6) ℂ) (d : Parameters) (j : Fin 6) : Normal :=
  projected w (centerProducts H) (delta (tangent u d)) (delta (quadratic h d)) j 0

/-- Evaluate a physical normal-action jet at the center of the released predictor. -/
noncomputable def normalJet (H : Matrix (Fin 6) (Fin 6) ℂ) (d : Parameters) (v : Normal)
    (j : Fin 6) : Normal :=
  projected w (normalWeight (centerProducts H) (normalLift normalColumn v))
    (delta (tangent u d)) (delta (quadratic h d)) j 0

/-- The physical derivative bounds that must be supplied by the center interval matrices. -/
structure CenterJets (H : Matrix (Fin 6) (Fin 6) ℂ) : Prop where
  residual1 : ∀ d : Parameters, ‖d‖ ≤ 1 → ‖residualJet H d 1‖ ≤ 1/65536
  residual2 : ∀ d : Parameters, ‖d‖ ≤ 1 → ‖residualJet H d 2‖ ≤ 3/65536
  residual3 : ∀ d : Parameters, ‖d‖ ≤ 1 → ‖residualJet H d 3‖ ≤ 13905631/32768
  residual4 : ∀ d : Parameters, ‖d‖ ≤ 1 → ‖residualJet H d 4‖ ≤ 23928195/65536
  normal0 : ∀ (d : Parameters) (v : Normal), ‖d‖ ≤ 1 → ‖v-normalJet H d v 0‖ ≤ (1/2048)*‖v‖
  normal1 : ∀ (d : Parameters) (v : Normal), ‖d‖ ≤ 1 → ‖normalJet H d v 1‖ ≤ mixedMax*‖v‖
  normal2 : ∀ (d : Parameters) (v : Normal), ‖d‖ ≤ 1 → ‖normalJet H d v 2‖ ≤ secondMax*‖v‖

private theorem slope (d : Parameters) (hd : ‖d‖ ≤ 1) : ‖flatten (tangent u d)‖ ≤ uMax := by
  refine (TangentControl2634.phase_norm d).trans ?_
  simpa only [mul_one,uMax] using mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 1+1/10^8)

private theorem curvature (d : Parameters) (hd : ‖d‖ ≤ 1) : ‖flatten (quadratic h d)‖ ≤ qMax := by
  refine (QuadraticFrameNorm.phase_quad2634 d).trans ?_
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
  have hr : DirectRateBudget.check2634.r ≠ 0 := by decide +kernel
  change _ = ((QuadraticScalars.ofDirect DirectRateBudget.check2634).rate:ℝ)
  rw [(QuadraticScalars.direct _ hr).1]
  norm_num [limits,QuadraticScalars.ofDirect,DirectRateBudget.check2634,DirectRateBudget.update,
    DirectRateBudget.rate,QuadraticNumeric.seed2634,uMax,qMax,cap,frameBound,mixedMax,secondMax]

private theorem residual_formula :
    let r := (limits.r:ℝ)
    let s := uMax+r*qMax
    (1/65536:ℝ)*r + (3/65536:ℝ)*r^2/2 + (13905631/32768:ℝ)*r^3/6 + (23928195/65536:ℝ)*r^4/24 +
      (16*(70*s^3*qMax+10*s^5+75*qMax^2*s))*r^5/120 = (limits.residual:ℝ) := by
  have hr : DirectRateBudget.check2634.r ≠ 0 := by decide +kernel
  change _ = ((QuadraticScalars.ofDirect DirectRateBudget.check2634).residual:ℝ)
  rw [(QuadraticScalars.direct _ hr).2]
  norm_num [limits,QuadraticScalars.ofDirect,DirectRateBudget.check2634,DirectRateBudget.update,
    QuadraticNumeric.seed2634,uMax,qMax,frameBound]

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
  have nw : ∀ x : EuclideanSpace ℝ (Fin 30), ‖Matrix.toEuclideanLin w x‖ ≤ 16*‖x‖ := TangentControl2634.projection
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
  · intro p hp
    have zero := PhysicalTaylorOrigin.residual_zero H q base first phys.2.1 w u h
    have r0 : (0:ℝ) ≤ (limits.r:ℝ) := by
      have size : ‖p‖ ≤ (limits.r:ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hp
      exact (norm_nonneg _).trans size
    have bound := PredictorBudget.residual w (horizontal q) u h (limits.r:ℝ) uMax qMax
      (1/65536) (3/65536) (13905631/32768) (23928195/65536) r0 u0 q0 nw unit zero slope curvature
      (by intro d hd; simpa only [wgt,residualJet] using jet.residual1 d hd)
      (by intro d hd; simpa only [wgt,residualJet] using jet.residual2 d hd)
      (by intro d hd; simpa only [wgt,residualJet] using jet.residual3 d hd)
      (by intro d hd; simpa only [wgt,residualJet] using jet.residual4 d hd) p hp
    exact bound.trans_eq residual_formula

#print axioms estimates
run_cmd do
  for ax in ← Lean.collectAxioms ``estimates do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PhysicalBall2634
