module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003UnitJetsThird
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthLine
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericQuarticVariation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericHigherJetsStrong
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.UnitJets
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0003
open NormalBasis (frameBound)
open NormalGram.Seed0 (length canonicalLeft)
open ExactCenterGram (normalJac)
open ExactCenterGram.Seed3.TangentPhysicalBridge (physical_inverse_norm)
open ForcedCompletion.Seed3 (actualH all_entries)
open FirstHessian (along phaseOf_length)
open FirstHessian.Seed3 (proposal proposal_op quadraticError)
open FirstHessian.Seed3.RawThird (direction curvature centerWeights)
open GramVariation (Phase delta)
open MatchedPhaseError (flatten)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (projected)

open HigherJets GramVariation StoredJacobian ProjectedPredictor
private theorem local_rotate_bound (z : Coefficients) (hz : ∀ i k, ‖z i k‖≤1) (i : P) (k : Fin 6) :
    ‖rotate z i k‖≤1 := by simpa [rotate,norm_mul] using hz i k
private theorem local_three_add_sub {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a+b-c‖≤‖a‖+‖b‖+‖c‖ :=
  (norm_sub_le _ _).trans (add_le_add (norm_add_le a b) (le_refl ‖c‖))

private theorem fifth_on_interval (W : Matrix (Fin 21) (Fin 30) ℝ)
    (op : ∀ x, length (W *ᵥ x) ≤ ((141/100):ℝ) * length x)
    (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1) (A B : Phase)
    (ha : ‖flatten A‖ ≤ 1001/1000) (hb : ‖flatten B‖ ≤ (699/500)) (t : ℝ)
    (ht : t ∈ Set.Icc 0 (10001/100000:ℝ)) :
    ‖projected W z (delta A) (delta B) 5 t‖ ≤ (469/1) := by
  let S := A+t • B
  let Z := stepWeights z A B t
  have speedCap : ‖flatten S‖ ≤ (1141/1000) := by
    have tc : t ≤ 10001/100000 := ht.2
    change ‖flatten (A+t • B)‖ ≤ _
    rw [map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    calc
      _ ≤ 1001/1000+(10001/100000:ℝ)*((699/500)) :=
        add_le_add ha (mul_le_mul tc hb (norm_nonneg _) (by norm_num))
      _ ≤ _ := by norm_num
  have z0 : ∀ i k, ‖Z i k‖ ≤ 1 := step_norm z hz A B t
  have high := generic_mixed_operator W ((141/100)) (by norm_num) op (rotate Z) (local_rotate_bound Z z0) S S [S,S,S] ((141/10)) (by norm_num) (by norm_num)
  have mid := generic_mixed_operator W ((141/100)) (by norm_num) op Z z0 S S [S,B] ((987/100)) (by norm_num) (by norm_num)
  have low := generic_mixed_operator W ((141/100)) (by norm_num) op (rotate Z) (local_rotate_bound Z z0) B B [S] ((141/20)) (by norm_num) (by norm_num)
  simp only [tailNorm,mul_one] at high mid low
  rw [fifth_formula]
  apply (local_three_add_sub _ _ _).trans
  simp only [norm_smul,Real.norm_ofNat]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left mid (by norm_num)) high)
    (mul_le_mul_of_nonneg_left low (by norm_num))).trans
  calc
    _ ≤ 10*(((987/100))*((1141/1000):ℝ)*((1141/1000))*(((1141/1000))*((699/500)))) +
      ((141/10))*((1141/1000))*((1141/1000))*(((1141/1000))*(((1141/1000))*((1141/1000)))) +
      15*(((141/20))*((699/500))*((699/500))*((1141/1000))) := by gcongr
    _ ≤ (469/1) := by norm_num

theorem fourth_fifth (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (flat : ∀ i k, ‖actualH h v i k‖=1) (p : Parameters) (unit : ‖p‖=1) :
    let W := canonicalLeft (normalJac (actualH h v))
    let z := centerWeights (actualH h v)
    ‖projected W z (delta (A h v p)) (delta (B h v p)) 4 0‖ ≤ ((473/100)) ∧
    ∀ t∈Set.Icc 0 (10001/100000:ℝ), ‖projected W z (delta (A h v p)) (delta (B h v p)) 5 t‖ ≤ ((469/1)) := by
  intro W z
  have weights : ∀ i k, ‖z i k‖≤1 := by intro i k; simp [z,centerWeights,flat]
  have sa := tangent_size _ _ hh hv p
  have sb := quadratic_size _ _ hh hv p
  have da := tangent_gap _ _ hh hv p
  have db := quadratic_gap _ _ hh hv p
  rw [unit,mul_one] at sa da
  rw [unit,one_pow,mul_one] at sb db
  have a0 : ‖flatten (direction p)‖≤((1000001/1000000)) := by
    rw [direction,along,phaseOf_length]
    have good := Seed0003TangentSpectral.proposal_op (fun j=>p j)
    rw [parameter_length,unit,mul_one] at good
    exact good
  have b0 : ‖flatten (curvature p)‖≤(frameBound:ℝ)*((279/200)) := by
    rw [←proposal_quadratic_eq]
    have good := HessianTensorTransport.norm_of_spectral proposal _ proposal_op p
    rw [unit,one_pow,mul_one] at good
    exact good
  have var := GenericQuarticVariation.fourth_direction_error W z (A h v p) (B h v p)
    (direction p) (curvature p) ((141/100)) ((1001/1000)) ((699/500)) ((1000001/1000000)) ((frameBound:ℝ)*((279/200)))
    ((97/500000)) (quadraticError:ℝ) (by norm_num)
    (physical_inverse_norm _ _ hh hv) weights sa sb a0 b0 da db
  have cand := RawFourth.proposal_fourth_bound (actualH h v) (all_entries _ _ hh hv) p
  rw [unit,one_pow,mul_one] at cand
  change ‖projected W z (delta (direction p)) (delta (curvature p)) 4 0‖ ≤ _ at cand
  refine ⟨?_, fun t ht => fifth_on_interval W (physical_inverse_norm _ _ hh hv) z weights _ _ sa sb t ht⟩
  let actual := projected W z (delta (A h v p)) (delta (B h v p)) 4 0
  let proposed := projected W z (delta (direction p)) (delta (curvature p)) 4 0
  have tri : ‖actual‖≤‖actual-proposed‖+‖proposed‖ := by
    simpa only [sub_add_cancel] using norm_add_le (actual-proposed) proposed
  exact (tri.trans (add_le_add var cand)).trans (by norm_num [quadraticError,frameBound])

#print axioms fourth_fifth
run_cmd do
  for n in [``fourth_fifth] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.UnitJets
