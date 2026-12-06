module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003RawThirdBound
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicPhysical
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawThird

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
open CubicDirections (order cube velocity acceleration)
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

private theorem cube_indices (a b c : Fin 4) :
    i1 (order (a,(b,c)))=a ∧ i2 (order (a,(b,c)))=b ∧ i3 (order (a,(b,c)))=c := by
  simp [i1,i2,i3]

theorem raw_entry (m : H6) (i : K) (a b c : Fin 4) :
    rawCoeff m i (order (a,(b,c))) = ∑ k,
      (secondWeight m i k*(hPhysical i k a b*uPhysical i k c+
        hPhysical i k b c*uPhysical i k a+hPhysical i k a c*uPhysical i k b)-
      weighted m i k*(uPhysical i k a*uPhysical i k b*uPhysical i k c)) := by
  have e := cube_indices a b c
  change scaledCoeff m i (order (a,(b,c)))/(coefficientScale:ℝ) = _
  rw [scaledCoeff,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [mixedNum,pureNum,e.1,e.2.1,e.2.2,uPhysical,hPhysical,
    coefficientScale,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_add,Int.cast_neg]
  have d : (uDen:ℝ) ≠ 0 := by norm_num [uDen]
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
    (rawCoeff m*ᵥ(fun j => cube p j)) i =
      ∑ k, (3*secondWeight m i k*delta (curvature p) (rowIndex i) k*
        delta (direction p) (rowIndex i) k-weighted m i k*(delta (direction p) (rowIndex i) k)^3) := by
  change (∑ j, rawCoeff m i j*cube p j)=_
  rw [←order.sum_comp (fun j => rawCoeff m i j*cube p j),Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,raw_entry,CubicDirections.cube_entry,Finset.sum_mul]
  have exchange (f : Fin 4 → Fin 4 → Fin 4 → Fin 6 → ℝ) :
      (∑ a, ∑ b, ∑ c, ∑ k, f a b c k) = ∑ k, ∑ a, ∑ b, ∑ c, f a b c k := by
    calc
      _ = ∑ a, ∑ b, ∑ k, ∑ c, f a b c k := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        exact Finset.sum_comm
      _ = ∑ a, ∑ k, ∑ b, ∑ c, f a b c k := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [exchange]
  apply Finset.sum_congr rfl
  intro k _
  have e := CubicDirections.contract_coefficients (fun a => p a) (uPhysical i k)
    (hPhysical i k) (secondWeight m i k) (-weighted m i k)
  rw [velocity_eq,acceleration_eq] at e
  simpa only [neg_mul,sub_eq_add_neg] using e

noncomputable def centerWeights (m : H6) (i : P) (k : Fin 6) : ℂ :=
  m (rows i).1 k*star (m (rows i).2 k)

theorem packed_line (m : H6) (p : Parameters) :
    pack (-((3:ℝ) • mixed (centerWeights m) (direction p) (curvature p) []) -
      mixed (rotate (centerWeights m)) (direction p) (direction p) [direction p]) =
      rawCoeff m*ᵥ(fun j => cube p j) := by
  funext i
  rw [raw_line]
  change CubicRow.component (isImag i) _ = _
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,mixed,bilinear,GramVariation.factors,
    HigherJets.rotate,mul_one,Complex.ofReal_one]
  rw [CubicRow.sum_components]
  apply Finset.sum_congr rfl
  intro k _
  cases e : isImag i <;>
    simp [secondWeight,weighted,ExactCenterGram.component,centerWeights,e] <;> ring

theorem proposal_cubic_bound (m : H6)
    (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j)) (p : Parameters) :
    ‖cubic (canonicalLeft (ExactCenterGram.normalJac m)) (centerWeights m) (direction p) (curvature p)‖ ≤
      ((503734450024113/156250000000000):ℝ)*‖p‖^3 := by
  rw [cubic,two,three,←map_smul,←map_neg,←map_sub,norm_project,packed_line,Matrix.mulVec_mulVec]
  have t := physical_projected_operator m box (fun j => cube p j)
  have e : length (fun j => cube p j) = ‖p‖^3 := by
    change Real.sqrt (∑ j, (cube p j)^2) = _
    rw [←EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _),CubicDirections.cube_norm]
  rw [e] at t
  simpa only [Rat.cast_div,Rat.cast_ofNat] using t

#print axioms proposal_cubic_bound
run_cmd do
  for n in [``raw_entry,``raw_line,``packed_line,``proposal_cubic_bound] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3.RawThird
