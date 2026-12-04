import MUB6Joint.PilotBox.TensorColumns
import MUB6Joint.PilotBox.PhysicalTensorGrid
import MUB6Joint.PilotBox.PredictorOriginJets
import Mathlib.Tactic.Module

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.CubicPredictor
open Matrix TangentArithmetic TensorColumns
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (delta bilinear trilinear)
open HigherJets (project rotate)
open DirectDifference (centerProducts)
open ProjectedPredictor (projected)
open PhysicalNormalMap (Parameters)
open PhysicalTensorGrid (grid)
open PhysicalTensorMap (evaluate mul mul_evaluate signed)
open PhysicalTensorChannel (sample)
open ProjectedTensorBox (Products physical)
open FirstOrderGram (horizontalDirection)

/-- The product for one tangent factor and one quadratic factor. -/
def mixedProducts (u : Grid 4) (q : Grid 16) : Products 64 := mul (grid u) (grid q)

/-- The product for the three tangent factors. -/
def pureProducts (u : Grid 4) : Products 64 := mul (grid u) (mul (grid u) (grid u))

/-- Exchange the first two slots in the mixed term. -/
def swap : Equiv.Perm (Fin 4 × Fin 4 × Fin 4) where
  toFun v := (v.2.1,v.1,v.2.2)
  invFun v := (v.2.1,v.1,v.2.2)
  left_inv := by rintro ⟨a,b,c⟩; rfl
  right_inv := by rintro ⟨a,b,c⟩; rfl

/-- Bring the last slot of the mixed term into the first position. -/
def cycle : Equiv.Perm (Fin 4 × Fin 4 × Fin 4) where
  toFun v := (v.2.2,v.1,v.2.1)
  invFun v := (v.2.1,v.2.2,v.1)
  left_inv := by rintro ⟨a,b,c⟩; rfl
  right_inv := by rintro ⟨a,b,c⟩; rfl

/-- The mixed matrix whose unsymmetrized entries use the second derivative sign. -/
noncomputable def mixedMatrix (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Inverse) (u : Grid 4) (q : Grid 16)
    (du dq : ℤ) : Matrix (Fin 21) (Fin 64) ℝ :=
  physical H B (signed 2 (mixedProducts u q)) (sample 2) (du*dq)

/-- The pure cubic matrix whose entries use the third derivative sign. -/
noncomputable def pureMatrix (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Inverse) (u : Grid 4)
    (du : ℤ) : Matrix (Fin 21) (Fin 64) ℝ :=
  physical H B (signed 3 (pureProducts u)) (sample 3) (du*(du*du))

/-- The columnwise sum used when checking the interval for the genuine cubic coefficient. -/
noncomputable def combined (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Inverse) (u : Grid 4) (q : Grid 16)
    (du dq : ℤ) : Matrix (Fin 21) (Fin 64) ℝ :=
  let M := mixedMatrix H B u q du dq
  M + M.submatrix id (cubePerm 4 swap) + M.submatrix id (cubePerm 4 cycle) + pureMatrix H B u du

/-- The checked cubic matrix acts as the actual third ray derivative after projection. -/
theorem action (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Inverse) (u : Grid 4) (q : Grid 16)
    (du dq : ℤ) (hu : 0 < du) (hq : 0 < dq) (p : Parameters) :
    let a := horizontalDirection u du p
    let b := horizontalDirection q dq (MixedTensor.dyad p p)
    projected (TangentDefect.leftMatrix B) (centerProducts H) (delta a) (delta b) 3 0 =
      Matrix.toEuclideanLin (combined H B u q du dq) (cube p) := by
  dsimp only
  let W := TangentDefect.leftMatrix B
  let a := horizontalDirection u du p
  let b := horizontalDirection q dq (MixedTensor.dyad p p)
  let M := mixedMatrix H B u q du dq
  let U := pureMatrix H B u du
  have mixedEval : Matrix.toEuclideanLin M (cube p) = -project W (bilinear (centerProducts H) a b) := by
    have exact_row (i : Fin 30) (k : Fin 6) :
        evaluate (mixedProducts u q) (du*dq) (cube p) i k =
          delta a (StoredJacobian.rowIndex i) k * delta b (StoredJacobian.rowIndex i) k := by
      rw [mixedProducts,cube,mul_evaluate,PhysicalTensorGrid.evaluation,PhysicalTensorGrid.evaluation]
    have action := PhysicalTensorMap.projection H B 2 (mixedProducts u q) (du*dq)
      (mul_pos hu hq) (cube p) (fun i k => delta a i k * delta b i k) exact_row
    refine action.symm.trans ?_
    rw [← map_neg]
    apply congrArg (project W)
    funext i
    simp only [bilinear,Pi.neg_apply,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (Complex.I^2 * centerProducts H i k) * _ = _
    rw [Complex.I_sq]
    ring
  have pureEval : Matrix.toEuclideanLin U (cube p) = -project W (trilinear (rotate (centerProducts H)) a a a) := by
    have exact_row (i : Fin 30) (k : Fin 6) :
        evaluate (pureProducts u) (du*(du*du)) (cube p) i k =
          (delta a (StoredJacobian.rowIndex i) k)^3 := by
      rw [pureProducts,cube,mul_evaluate,mul_evaluate]
      simp only [PhysicalTensorGrid.evaluation]
      change delta a _ _ * (delta a _ _ * delta a _ _) = _
      ring
    have action := PhysicalTensorMap.projection H B 3 (pureProducts u) (du*(du*du))
      (mul_pos hu (mul_pos hu hu)) (cube p) (fun i k => (delta a i k)^3) exact_row
    refine action.symm.trans ?_
    rw [← map_neg]
    apply congrArg (project W)
    funext i
    simp only [trilinear,Pi.neg_apply,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (Complex.I^3 * centerProducts H i k) * _ = _
    simp only [pow_succ (Complex.I) 2,Complex.I_sq,neg_one_mul,rotate,Complex.ofReal_pow,Complex.ofReal_mul]
    ring
  have swaps := cube_reindex M swap p (by intro i j k; dsimp [swap]; ring)
  have cycled := cube_reindex M cycle p (by intro i j k; dsimp [cycle]; ring)
  rw [PredictorOriginJets.third]
  change -(3:ℝ) • project W (bilinear (centerProducts H) a b) -
    project W (trilinear (rotate (centerProducts H)) a a a) =
    Matrix.toEuclideanLin (M + M.submatrix id (cubePerm 4 swap) + M.submatrix id (cubePerm 4 cycle) + U) (cube p)
  simp only [map_add, LinearMap.add_apply, swaps, cycled, mixedEval, pureEval]
  module

#print axioms action
run_cmd do
  for ax in ← Lean.collectAxioms ``action do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CubicPredictor
