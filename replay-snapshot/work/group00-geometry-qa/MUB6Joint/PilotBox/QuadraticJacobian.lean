import MUB6Joint.PilotBox.PhysicalTensorGrid
import MUB6Joint.PilotBox.TensorEnclosures
import MUB6Joint.PilotBox.RaySecond
import MUB6Joint.PilotBox.RayCoefficients
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectNormalDerivative

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.QuadraticJacobian
open Matrix TangentArithmetic TensorEnclosures
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (Phase delta bilinear trilinear)
open HigherJets (project)
open DirectDifference (centerProducts normalLift)
open ProjectedPredictor (Normal projected)
open PhysicalNormalMap (Parameters)
open PhysicalTensorGrid (grid)
open PhysicalTensorMap (evaluate mul mul_evaluate signed)
open PhysicalTensorChannel (sample)
open ProjectedTensorBox (physical)
open FirstOrderGram (phaseColumns horizontalDirection)
open NormalBasis (normalColumn expanded xscale frame_int)
open QuadraticRayJacobian (normalWeight)

/-- The columns of the normal phase frame are the original frozen integer columns. -/
theorem normal_columns (v : Normal) : horizontalDirection expanded xscale v = normalLift normalColumn v := by
  unfold horizontalDirection normalLift
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext p k
  exact (frame_int (p,k) i).symm

/-- The first predictor derivative of the normal action has one tangent factor and one normal factor. -/
def firstTerm (u : Grid 4) (du : ℤ) : Term 84 :=
  ⟨signed 2 (mul (grid u) (grid expanded)), sample 2, du*xscale⟩

/-- The second predictor derivative has the mixed curvature term and the ambient third derivative. -/
def secondTerms (u : Grid 4) (q : Grid 16) (du dq : ℤ) : Fin 2 → Term 336 :=
  ![⟨signed 2 (mul (grid q) (grid expanded)),sample 2,dq*xscale⟩,
    ⟨signed 3 (mul (mul (grid u) (grid u)) (grid expanded)),sample 3,(du*du)*xscale⟩]

/-- The first predictor derivative of the physical normal action equals the ordered mixed matrix action. -/
theorem first_action (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Inverse) (u : Grid 4) (du : ℤ)
    (hu : 0 < du) (hx : 0 < xscale) (p : Parameters) (b : Phase) (v : Normal) :
    let a := horizontalDirection u du p
    projected (TangentDefect.leftMatrix B) (normalWeight (centerProducts H) (normalLift normalColumn v))
      (delta a) (delta b) 1 0 =
      Matrix.toEuclideanLin (physical H B (firstTerm u du).products (firstTerm u du).sample (firstTerm u du).den)
        (MixedTensor.dyad p v) := by
  dsimp only
  let a := horizontalDirection u du p
  let d := normalLift normalColumn v
  have row (i : Fin 30) (k : Fin 6) :
      evaluate (mul (grid u) (grid expanded)) (du*xscale) (MixedTensor.dyad p v) i k =
        delta a (StoredJacobian.rowIndex i) k*delta d (StoredJacobian.rowIndex i) k := by
    rw [mul_evaluate,PhysicalTensorGrid.evaluation,PhysicalTensorGrid.evaluation,normal_columns]
  rw [RayCoefficients.first_at_zero]
  refine Eq.trans ?_ (PhysicalTensorMap.projection H B 2 (mul (grid u) (grid expanded)) (du*xscale)
    (mul_pos hu hx) (MixedTensor.dyad p v) (fun i k => delta a i k * delta d i k) row)
  apply congrArg (project _)
  funext i
  simp only [bilinear]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = (Complex.I^2*centerProducts H i k)*_
  rw [Complex.I_sq]
  ring

/-- The second predictor derivative of the physical normal action equals the sum of the two ordered tensor terms. -/
theorem second_action (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Inverse) (u : Grid 4) (q : Grid 16)
    (du dq : ℤ) (hu : 0 < du) (hq : 0 < dq) (hx : 0 < xscale) (p : Parameters) (v : Normal) :
    let a := horizontalDirection u du p
    let b := horizontalDirection q dq (MixedTensor.dyad p p)
    projected (TangentDefect.leftMatrix B) (normalWeight (centerProducts H) (normalLift normalColumn v))
      (delta a) (delta b) 2 0 =
      Matrix.toEuclideanLin (combined H B (secondTerms u q du dq)) (MixedTensor.dyad (MixedTensor.dyad p p) v) := by
  dsimp only
  let a := horizontalDirection u du p
  let b := horizontalDirection q dq (MixedTensor.dyad p p)
  let d := normalLift normalColumn v
  let x := MixedTensor.dyad (MixedTensor.dyad p p) v
  let T := secondTerms u q du dq
  let w := TangentDefect.leftMatrix B
  have first : project w (bilinear (fun i k => -centerProducts H i k) b d) =
      Matrix.toEuclideanLin (physical H B (T 0).products (T 0).sample (T 0).den) x := by
    have row (i : Fin 30) (k : Fin 6) : evaluate (mul (grid q) (grid expanded)) (dq*xscale) x i k =
        delta b (StoredJacobian.rowIndex i) k*delta d (StoredJacobian.rowIndex i) k := by
      dsimp only [x]
      rw [mul_evaluate,PhysicalTensorGrid.evaluation,PhysicalTensorGrid.evaluation,normal_columns]
    refine Eq.trans ?_ (PhysicalTensorMap.projection H B 2 (mul (grid q) (grid expanded)) (dq*xscale)
      (mul_pos hq hx) x (fun i k => delta b i k * delta d i k) row)
    apply congrArg (project w)
    funext i
    simp only [bilinear]
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = (Complex.I^2*centerProducts H i k)*_
    rw [Complex.I_sq]
    ring
  have second : project w (trilinear (fun i k => -Complex.I*centerProducts H i k) a a d) =
      Matrix.toEuclideanLin (physical H B (T 1).products (T 1).sample (T 1).den) x := by
    have row (i : Fin 30) (k : Fin 6) : evaluate (mul (mul (grid u) (grid u)) (grid expanded))
        ((du*du)*xscale) x i k = delta a (StoredJacobian.rowIndex i) k*
          delta a (StoredJacobian.rowIndex i) k*delta d (StoredJacobian.rowIndex i) k := by
      dsimp only [x]
      rw [mul_evaluate,mul_evaluate]
      simp only [PhysicalTensorGrid.evaluation,normal_columns]
      rfl
    refine Eq.trans ?_ (PhysicalTensorMap.projection H B 3 (mul (mul (grid u) (grid u)) (grid expanded))
      ((du*du)*xscale) (mul_pos (mul_pos hu hu) hx) x (fun i k => delta a i k * delta a i k * delta d i k) row)
    apply congrArg (project w)
    funext i
    simp only [trilinear]
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = (Complex.I^3*centerProducts H i k)*_
    rw [pow_succ (Complex.I) 2,Complex.I_sq,neg_one_mul]
  rw [RaySecond.normal_at_zero,first,second,combined,map_sum,LinearMap.sum_apply,Fin.sum_univ_two]

#print axioms normal_columns
#print axioms first_action
#print axioms second_action
run_cmd do
  for decl in [``normal_columns, ``first_action, ``second_action] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.QuadraticJacobian
