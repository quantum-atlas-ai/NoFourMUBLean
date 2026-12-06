module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawFourthBound
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicPhysical
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth

open NormalGram (K N)
open NormalGram.Seed0 (length canonicalLeft)
open NormalBasis (Cell frame)
open StoredJacobian (P rows rowIndex isImag)
open ExactCenterGram (H6 pack weighted)
open QuadraticProposal (secondWeight)
open ForcedCompletion.Seed3 (centerBox)
open FirstTangent.Seed3 (proposalFrame)
open GramVariation (Phase delta mixed bilinear factors)
open PhysicalNormalMap (Parameters)
open FirstHessian (phaseOf along phaseOf_length)
open CubicDirections (velocity acceleration)
open QuarticDirections (order quart)
open ProjectedPredictor (projected)
open HessianTensorTransport (dyad)
open HigherJets (project rotate norm_project)
open FirstCubic (cubic two three)

noncomputable def direction (p : Parameters) : Phase := along proposalFrame p
noncomputable def curvature (p : Parameters) : Phase :=
  phaseOf ((frame*proposal)*ᵥ(fun j => dyad p j))
noncomputable def uPhysical (i : K) (k : Fin 6) (a : Fin 4) : ℝ :=
  (uDiff i k a:ℝ)/(uDen:ℝ)
noncomputable def hPhysical (i : K) (k : Fin 6) (a b : Fin 4) : ℝ :=
  (hDiff i k (pair a b):ℝ)/(uDen:ℝ)

private theorem first_lookup (i : K) (k : Fin 6) (j : Fin 4) :
    uPhysical i k j =
      proposalFrame ((rows (rowIndex i)).1,k) j-proposalFrame ((rows (rowIndex i)).2,k) j := by
  simp only [uPhysical,uDiff,proposalFrame,u_binding,Int.cast_sub,Rat.cast_div,Rat.cast_intCast,sub_div]

private theorem second_lookup (i : K) (k : Fin 6) (a b : Fin 4) :
    hPhysical i k a b =
      (frame*proposal) ((rows (rowIndex i)).1,k) (pair a b)-
      (frame*proposal) ((rows (rowIndex i)).2,k) (pair a b) := by
  simp only [hPhysical,hDiff,frame_proposal_lookup,h0,Int.cast_sub,Rat.cast_div,Rat.cast_intCast,sub_div]

private theorem quart_indices (a b c d : Fin 4) :
    i1 (order (a,(b,(c,d))))=a ∧ i2 (order (a,(b,(c,d))))=b ∧
      i3 (order (a,(b,(c,d))))=c ∧ i4 (order (a,(b,(c,d))))=d := by
  simp [i1,i2,i3,i4]

theorem raw_entry (m : H6) (i : K) (a b c d : Fin 4) :
    rawCoeff m i (order (a,(b,(c,d)))) = ∑ k,
      (secondWeight m i k*(-uPhysical i k a*uPhysical i k b*uPhysical i k c*uPhysical i k d+
        hPhysical i k a b*hPhysical i k c d+hPhysical i k a c*hPhysical i k b d+
        hPhysical i k a d*hPhysical i k b c)-
      weighted m i k*(hPhysical i k a b*uPhysical i k c*uPhysical i k d+
        hPhysical i k a c*uPhysical i k b*uPhysical i k d+
        hPhysical i k a d*uPhysical i k b*uPhysical i k c+
        hPhysical i k b c*uPhysical i k a*uPhysical i k d+
        hPhysical i k b d*uPhysical i k a*uPhysical i k c+
        hPhysical i k c d*uPhysical i k a*uPhysical i k b)) := by
  have e := quart_indices a b c d
  change scaledCoeff m i (order (a,(b,(c,d))))/(coefficientScale:ℝ) = _
  rw [scaledCoeff,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [mixedNum,pureNum,e.1,e.2.1,e.2.2.1,e.2.2.2,uPhysical,hPhysical,
    coefficientScale,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_add,Int.cast_neg]
  have ne : (uDen:ℝ) ≠ 0 := by norm_num [uDen]
  field_simp; ring

private theorem velocity_eq (p : Parameters) (i : K) (k : Fin 6) :
    velocity (fun a => p a) (uPhysical i k) = delta (direction p) (rowIndex i) k := by
  simp only [velocity,first_lookup,direction,along,phaseOf,delta,Matrix.mulVec,dotProduct,
    sub_mul,Finset.sum_sub_distrib]

private theorem acceleration_eq (p : Parameters) (i : K) (k : Fin 6) :
    acceleration (fun a => p a) (hPhysical i k) = delta (curvature p) (rowIndex i) k := by
  change (∑ a, ∑ b, hPhysical i k a b*p a*p b) =
    (∑ j, (frame*proposal) ((rows (rowIndex i)).1,k) j*dyad p j)-
    ∑ j, (frame*proposal) ((rows (rowIndex i)).2,k) j*dyad p j
  rw [←Finset.sum_sub_distrib,←HessianTensorTransport.order.sum_comp]
  simp only [Fintype.sum_prod_type,HessianTensorTransport.dyad_order,second_lookup,pair]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem raw_line (m : H6) (p : Parameters) (i : K) :
    (rawCoeff m*ᵥ(fun j => quart p j)) i =
      ∑ k, (secondWeight m i k*(-(delta (direction p) (rowIndex i) k)^4+
        3*(delta (curvature p) (rowIndex i) k)^2)-
        6*weighted m i k*delta (curvature p) (rowIndex i) k*(delta (direction p) (rowIndex i) k)^2) := by
  change (∑ j, rawCoeff m i j*quart p j)=_
  rw [←order.sum_comp (fun j => rawCoeff m i j*quart p j),Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,raw_entry,QuarticDirections.quart_entry,Finset.sum_mul]
  have exchange (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 6 → ℝ) :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ k, f a b c d k) = ∑ k, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d k := by
    calc
      _ = ∑ a, ∑ b, ∑ c, ∑ k, ∑ d, f a b c d k := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        exact Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ k, ∑ c, ∑ d, f a b c d k := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        exact Finset.sum_comm
      _ = ∑ a, ∑ k, ∑ b, ∑ c, ∑ d, f a b c d k := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [exchange]
  apply Finset.sum_congr rfl
  intro k _
  have e := QuarticDirections.contract_coefficients (fun a => p a) (uPhysical i k)
    (hPhysical i k) (secondWeight m i k) (weighted m i k)
  rw [velocity_eq,acceleration_eq] at e
  exact e

noncomputable def centerWeights (m : H6) (i : P) (k : Fin 6) : ℂ :=
  m (rows i).1 k*star (m (rows i).2 k)

theorem packed_line (m : H6) (p : Parameters) :
    pack (mixed (centerWeights m) (direction p) (direction p) [direction p,direction p] -
      (3:ℝ) • mixed (centerWeights m) (curvature p) (curvature p) [] -
      (6:ℝ) • mixed (rotate (centerWeights m)) (direction p) (direction p) [curvature p]) =
       rawCoeff m*ᵥ(fun j => quart p j) := by
  funext i
  rw [raw_line]
  change CubicRow.component (isImag i) _ = _
  simp only [Pi.sub_apply,Pi.smul_apply,mixed,bilinear,GramVariation.factors,
    HigherJets.rotate,mul_one,Complex.ofReal_one]
  rw [Complex.real_smul,Complex.real_smul,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  cases e : isImag i <;> simp only [CubicRow.component,ite_true,Bool.false_eq_true,
    ite_false,Complex.re_sum,Complex.im_sum] <;> apply Finset.sum_congr rfl <;> intro k _
  all_goals
    simp [secondWeight,weighted,ExactCenterGram.component,centerWeights,e,
      Complex.mul_re,Complex.mul_im]
    ring

theorem proposal_fourth_bound (m : H6)
    (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j)) (p : Parameters) :
    ‖projected (canonicalLeft (ExactCenterGram.normalJac m)) (centerWeights m)
        (delta (direction p)) (delta (curvature p)) 4 0‖ ≤
      ((881279918678087/195312500000000):ℝ)*‖p‖^4 := by
  have zw : HigherJets.stepWeights (centerWeights m) (direction p) (curvature p) 0 = centerWeights m := by
    funext i k
    simp [HigherJets.stepWeights]
  rw [HigherJets.fourth_formula]
  simp only [zero_smul,add_zero,zw]
  rw [←map_smul,←map_smul,←map_sub,←map_sub,norm_project,packed_line,Matrix.mulVec_mulVec]
  have t := physical_projected_operator m box (fun j => quart p j)
  have e : length (fun j => quart p j) = ‖p‖^4 := by
    change Real.sqrt (∑ j, (quart p j)^2) = _
    rw [←EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _),QuarticDirections.quart_norm]
  rw [e] at t
  simpa only [Rat.cast_div,Rat.cast_ofNat] using t

#print axioms proposal_fourth_bound
run_cmd do
  for n in [``raw_entry,``raw_line,``packed_line,``proposal_fourth_bound] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawFourth
