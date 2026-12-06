module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoTrueQuadratic
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoTangentSpectral
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoRawCubicLine
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericCubicVariation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericHigherJetsStrong
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoPhysicalInverseStrong
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericTangentOperator
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed2.UnitJets
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0002
open NormalBasis (Cell frame frameBound normalCombination)
open NormalGram (K N)
open NormalGram.Seed0 (length length_nonneg canonicalLeft)
open ExactCenterGram (normalJac)
open ExactCenterGram.Seed2 (physical_inverse_norm_strong)
open ForcedCompletion.Seed2 (actualH all_entries)
open FirstTangent (Param magnitude)
open FirstTangent.Seed2 (tangent proposalFrame true_tangent_proposal_error)
open FirstHessian (along phaseOf phaseOf_length)
open FirstHessian.Seed2 (trueVector proposedVector quadraticError true_vector_error trueNormalTensor true_normal_action proposal)
open FirstHessian.Seed2.CubicData (direction curvature centerWeights proposal_cubic_bound)
open GramVariation (Phase delta)
open MatchedPhaseError (flatten quadratic)
open SourceChartCoordinates (quadraticColumn)
open HessianTensorTransport (coefficients dyad)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (projected)

private theorem parameter_length (p : Parameters) : length (fun j => p j) = ‖p‖ := by
  change Real.sqrt (∑ j, (p j)^2) = ‖p‖
  rw [← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]

noncomputable def A (h v : Space) (p : Parameters) : Phase := along (tangent (actualH h v)) p
noncomputable def B (h v : Space) (p : Parameters) : Phase := phaseOf (trueVector h v p)

theorem actual_tangent_op (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (x : Param → ℝ) :
    length (tangent (actualH h v)*ᵥx) ≤ (1001/1000:ℝ)*length x := by
  have b := GenericTangentOperator.tangent_operator_bound (tangent (actualH h v)) proposalFrame
    (1000001/1000000) (242/10^6) (by norm_num)
    SeedTwoTangentSpectral.spectral_pos (true_tangent_proposal_error h v hh hv) x
  exact b.trans (mul_le_mul_of_nonneg_right (by norm_num) (length_nonneg _))

theorem tangent_size (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (p : Parameters) :
    ‖flatten (A h v p)‖ ≤ (1001/1000:ℝ)*‖p‖ := by
  rw [A,along,phaseOf_length,←parameter_length p]
  exact actual_tangent_op _ _ hh hv _

private theorem proposal_curvature (p : Parameters) : curvature p = phaseOf (proposedVector p) := by
  change phaseOf ((frame*proposal)*ᵥ(fun j => dyad p j)) =
    phaseOf (frame*ᵥ(proposal*ᵥ(fun j => dyad p j)))
  rw [←Matrix.mulVec_mulVec]

private theorem proposal_quadratic_eq (p : Parameters) :
    quadratic (quadraticColumn (coefficients proposal)) p = curvature p := by
  rw [HessianTensorTransport.action,curvature,←Matrix.mulVec_mulVec]
  ext i k
  simp only [phaseOf,normalCombination,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,mulVec,dotProduct,frame]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem tangent_gap (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (p : Parameters) :
    ‖flatten (A h v p-direction p)‖ ≤ (242/10^6:ℝ)*‖p‖ := by
  have e : A h v p-direction p = phaseOf ((tangent (actualH h v)-proposalFrame)*ᵥ(fun j => p j)) := by
    rw [Matrix.sub_mulVec]
    rfl
  rw [e,phaseOf_length,←parameter_length p]
  exact (GenericQuadratic.matrix_directions _ _).trans
    (mul_le_mul_of_nonneg_right (true_tangent_proposal_error h v hh hv) (length_nonneg _))

theorem quadratic_gap (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (p : Parameters) :
    ‖flatten (B h v p-curvature p)‖ ≤ (quadraticError:ℝ)*‖p‖^2 := by
  rw [proposal_curvature,B]
  change ‖flatten (phaseOf (trueVector h v p-proposedVector p))‖ ≤ _
  rw [phaseOf_length]
  exact true_vector_error _ _ hh hv p

theorem quadratic_size (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (p : Parameters) :
    ‖flatten (B h v p)‖ ≤ (1302/1000:ℝ)*‖p‖^2 := by
  have prop : ‖flatten (curvature p)‖ ≤ (frameBound:ℝ)*(259/200:ℝ)*‖p‖^2 := by
    rw [←proposal_quadratic_eq]
    exact HessianTensorTransport.norm_of_spectral proposal _ proposal_op p
  have diff := quadratic_gap _ _ hh hv p
  have tri : ‖flatten (B h v p)‖ ≤ ‖flatten (B h v p-curvature p)‖ + ‖flatten (curvature p)‖ := by
    rw [map_sub]
    simpa only [sub_add_cancel] using norm_add_le (flatten (B h v p)-flatten (curvature p)) (flatten (curvature p))
  calc
    _ ≤ (quadraticError:ℝ)*‖p‖^2+(frameBound:ℝ)*(259/200:ℝ)*‖p‖^2 := tri.trans (add_le_add diff prop)
    _ = ((quadraticError:ℝ)+(frameBound:ℝ)*(259/200:ℝ))*‖p‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [quadraticError,frameBound]) (sq_nonneg _)

/-- The exact physical center and the proposed raw cubic share the same W,z.
Only the two true direction errors enter the perturbation. -/
theorem third_bound (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (flat : ∀ i k, ‖actualH h v i k‖=1) (p : Parameters) (unit : ‖p‖=1) :
    ‖projected (canonicalLeft (normalJac (actualH h v))) (centerWeights (actualH h v))
      (delta (A h v p)) (delta (B h v p)) 3 0‖ ≤ 47/10 := by
  let W := canonicalLeft (normalJac (actualH h v))
  let z := centerWeights (actualH h v)
  have weights : ∀ i k, ‖z i k‖≤1 := by intro i k; simp [z,centerWeights,flat]
  have sa := tangent_size _ _ hh hv p
  have sb := quadratic_size _ _ hh hv p
  have da := tangent_gap _ _ hh hv p
  have db := quadratic_gap _ _ hh hv p
  rw [unit, mul_one] at sa da
  rw [unit,one_pow,mul_one] at sb db
  have a0 : ‖flatten (direction p)‖≤1000001/1000000 := by
    rw [direction,along,phaseOf_length]
    have good := SeedTwoTangentSpectral.proposal_op (fun j=>p j)
    rw [parameter_length,unit,mul_one] at good
    exact good
  have var := GenericCubicVariation.cubic_direction_error W z (A h v p) (B h v p)
    (direction p) (curvature p) (7/5) (1001/1000) (1302/1000)
    (1000001/1000000) (242/10^6) (quadraticError:ℝ) (by norm_num)
    (physical_inverse_norm_strong _ _ hh hv) weights sa sb a0 da db
  have cand := proposal_cubic_bound (actualH h v) W (all_entries _ _ hh hv)
    (physical_inverse_norm_strong _ _ hh hv) p
  rw [unit,one_pow,mul_one] at cand
  rw [FirstCubic.third_formula]
  let actual := FirstCubic.cubic W z (A h v p) (B h v p)
  let proposed := FirstCubic.cubic W z (direction p) (curvature p)
  have tri : ‖actual‖ ≤ ‖actual-proposed‖ + ‖proposed‖ := by
    simpa only [sub_add_cancel] using norm_add_le (actual-proposed) proposed
  apply tri.trans
  exact (add_le_add var cand).trans (by norm_num [quadraticError,frameBound])

/-- The uniform high derivatives use the global true inverse, not the proposal. -/
theorem fourth_fifth (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (flat : ∀ i k, ‖actualH h v i k‖=1) (p : Parameters) (unit : ‖p‖=1) :
    let W := canonicalLeft (normalJac (actualH h v))
    let z := centerWeights (actualH h v)
    ‖projected W z (delta (A h v p)) (delta (B h v p)) 4 0‖ ≤ 92 ∧
    ∀ t∈Set.Icc 0 (10001/100000:ℝ), ‖projected W z (delta (A h v p)) (delta (B h v p)) 5 t‖ ≤ 450 := by
  intro W z
  have weights : ∀ i k, ‖z i k‖≤1 := by intro i k; simp [z,centerWeights,flat]
  have sa := tangent_size _ _ hh hv p
  have sb := quadratic_size _ _ hh hv p
  rw [unit,mul_one] at sa
  rw [unit,one_pow,mul_one] at sb
  exact ⟨HigherJets.strong_fourth_at_center W (physical_inverse_norm_strong _ _ hh hv) z weights _ _ sa sb,
    fun t ht => HigherJets.strong_fifth_on_interval W (physical_inverse_norm_strong _ _ hh hv) z weights _ _ sa sb t ht⟩

#print axioms third_bound
#print axioms fourth_fifth
run_cmd do
  for n in [``actual_tangent_op,``quadratic_size,``third_bound,``fourth_fifth] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed2.UnitJets
