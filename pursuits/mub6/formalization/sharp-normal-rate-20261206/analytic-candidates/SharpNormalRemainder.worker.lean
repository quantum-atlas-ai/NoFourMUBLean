import MUB6Joint.NormalPathBinding
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericHigherJets
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open Matrix

namespace QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference.Ray

open StoredJacobian GramVariation PhysicalNormalMap PublishedProjection ProjectedGram
open ProjectedPredictor (Normal projected)
open DirectDifference PredictorJets
open HigherJets (generic_mixed_operator project tailNorm)
open MatchedPhaseError (flatten)

/-- The normal derivative along an independent linear normal ray, after the parameter
has already been shifted.  This is the definition consumed by `SharpRayConsumer`. -/
noncomputable def normalCurve (w : Matrix (Fin 21) (Fin 30) ℝ) (z : P→Fin 6→ℂ)
    (u : Fin 4→Phase) (h : Fin 4→Fin 4→Phase) (d : Fin 21→Phase)
    (p : Parameters) (v q : Normal) (n : Fin 6) (t : ℝ) : Normal :=
  projected w (shiftedWeights z u h d p v) (normalSpeed d q) (fun _ _=>0) n t

private theorem projected_eq_project (w : Matrix (Fin 21) (Fin 30) ℝ)
    (z : P→Fin 6→ℂ) (a b : ProjectedPredictor.Directions) (n : Fin 6) (t : ℝ) :
    projected w z a b n t =
      project w (fun p => PredictorJets.row (z p) (a p) (b p) n t) := by
  rfl

private theorem divided_weight_bound (z : P→Fin 6→ℂ)
    (hz : ∀ i k, ‖z i k‖ ≤ 1) (a : Phase) (i : P) (k : Fin 6) :
    ‖(-Complex.I)*z i k*dividedPhase (delta a i k)‖ ≤ 1 := by
  calc
    ‖(-Complex.I)*z i k*dividedPhase (delta a i k)‖ =
        ‖z i k‖*‖dividedPhase (delta a i k)‖ := by simp [norm_mul]
    _ ≤ 1*1 := mul_le_mul (hz i k) (norm_dividedPhase _) (norm_nonneg _) zero_le_one
    _ = 1 := mul_one

private theorem rotated_weight_bound (z : P→Fin 6→ℂ)
    (hz : ∀ i k, ‖z i k‖ ≤ 1) (a b : Phase) (t : ℝ) (i : P) (k : Fin 6) :
    ‖(-Complex.I)*z i k*
      Complex.exp (Complex.I*((delta a i k+t*delta b i k : ℝ):ℂ))‖ ≤ 1 := by
  simpa [norm_mul] using hz i k

/-- The shifted first normal jet minus the origin first jet is exactly a mixed jet with
the actual displacement in its tail and the actual divided phase in its coefficient. -/
private theorem first_normal_difference_expression (w : Matrix (Fin 21) (Fin 30) ℝ)
    (z : P→Fin 6→ℂ) (u : Fin 4→Phase) (h : Fin 4→Fin 4→Phase)
    (d : Fin 21→Phase) (p : Parameters) (v q : Normal) :
    normalCurve w z u h d p v q 1 0 -
        projected w (weights z d v) (normalSpeed d q) (fun _ _=>0) 1 0 =
      project w (mixed
        (fun i k => (-Complex.I)*z i k*
          dividedPhase (delta (displacement u h d p 0) i k))
        (normalLift d v) (normalLift d q) [displacement u h d p 0]) := by
  rw [normalCurve, projected_eq_project, projected_eq_project]
  change project w _ - project w _ = project w _
  rw [← map_sub]
  congr 1
  funext i
  simp only [PredictorJets.row, PredictorJets.term, PredictorJets.coeff,
    shiftedWeights, weights, normalSpeed, mixed, bilinear, factors,
    normal_lift_delta, Pi.sub_apply, Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    mul_one, zero_mul, zero_div, add_zero, Complex.ofReal_zero, Complex.ofReal_mul]
  have factor := divided_factor
    ((z i k)*(delta (normalLift d v) i k:ℂ)*(delta (normalLift d q) i k:ℂ))
    (delta (displacement u h d p 0) i k)
  calc
    _ = Complex.I*(Complex.I*((z i k)*(delta (normalLift d v) i k:ℂ)*
          (delta (normalLift d q) i k:ℂ))*
          (Complex.exp (Complex.I*(delta (displacement u h d p 0) i k:ℂ))-1)) := by ring
    _ = Complex.I*((-(z i k)*(delta (normalLift d v) i k:ℂ)*
          (delta (normalLift d q) i k:ℂ))*dividedPhase
          (delta (displacement u h d p 0) i k))*
          (delta (displacement u h d p 0) i k:ℂ)) := by rw [factor]
    _ = _ := by ring

/-- The second normal jet is exactly a mixed jet with two copies of the normal speed and
the instantaneous, unit-bounded phasor as its coefficient. -/
private theorem second_normal_expression (w : Matrix (Fin 21) (Fin 30) ℝ)
    (z : P→Fin 6→ℂ) (u : Fin 4→Phase) (h : Fin 4→Fin 4→Phase)
    (d : Fin 21→Phase) (p : Parameters) (v q : Normal) (t : ℝ) :
    normalCurve w z u h d p v q 2 t =
      project w (mixed
        (fun i k => (-Complex.I)*z i k*Complex.exp
          (Complex.I*((delta (displacement u h d p 0) i k+
            t*delta (normalLift d q) i k : ℝ):ℂ)))
        (normalLift d v) (normalLift d q) [normalLift d q]) := by
  rw [normalCurve, projected_eq_project]
  congr 1
  funext i
  simp only [PredictorJets.row, PredictorJets.term, PredictorJets.coeff,
    shiftedWeights, weights, normalSpeed, mixed, bilinear, factors,
    normal_lift_delta]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    mul_one, zero_mul, zero_div, add_zero, Complex.ofReal_zero, Complex.ofReal_mul,
    Complex.ofReal_add]
  have exponent :
      Complex.exp (Complex.I*(delta (displacement u h d p 0) i k:ℂ)) *
        Complex.exp (Complex.I*((delta (normalLift d q) i k:ℂ)*(t:ℂ))) =
      Complex.exp (Complex.I*((delta (displacement u h d p 0) i k:ℂ)+
        (t:ℂ)*(delta (normalLift d q) i k:ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [exponent]
  ring

/-- First true normal-ray bound.  The only estimates are the genuine norm of `w`, the
unit bound on `z`, and the order condition for one additional displacement factor. -/
theorem normal_first_difference_bound (w : Matrix (Fin 21) (Fin 30) ℝ)
    (z : P→Fin 6→ℂ) (u : Fin 4→Phase) (h : Fin 4→Fin 4→Phase)
    (d : Fin 21→Phase) (p : Parameters) (v q : Normal) (ω L : ℝ)
    (hω : 0 ≤ ω) (hL : 0 ≤ L)
    (op : ∀ x, NormalGram.Seed0.length (w*ᵥx) ≤ ω*NormalGram.Seed0.length x)
    (hz : ∀ i k, ‖z i k‖ ≤ 1)
    (horder : 24*ω^2 ≤ L^2) :
    ‖normalCurve w z u h d p v q 1 0 -
        projected w (weights z d v) (normalSpeed d q) (fun _ _=>0) 1 0‖ ≤
      L*‖flatten (normalLift d v)‖*‖flatten (normalLift d q)‖*
        ‖flatten (displacement u h d p 0)‖ := by
  let A := displacement u h d p 0
  let V := normalLift d v
  let Q := normalLift d q
  let Z : P→Fin 6→ℂ := fun i k =>
    (-Complex.I)*z i k*dividedPhase (delta A i k)
  have hZ : ∀ i k, ‖Z i k‖ ≤ 1 := divided_weight_bound z hz A
  have expression := first_normal_difference_expression w z u h d p v q
  rw [expression]
  have bound := generic_mixed_operator w ω hω op Z hZ V Q [A] L hL
    (by simpa using horder)
  simpa [A, V, Q, tailNorm] using bound

/-- Second true normal-ray bound, uniform in the real normal-ray parameter. -/
theorem normal_second_bound (w : Matrix (Fin 21) (Fin 30) ℝ)
    (z : P→Fin 6→ℂ) (u : Fin 4→Phase) (h : Fin 4→Fin 4→Phase)
    (d : Fin 21→Phase) (p : Parameters) (v q : Normal) (ω L : ℝ)
    (hω : 0 ≤ ω) (hL : 0 ≤ L)
    (op : ∀ x, NormalGram.Seed0.length (w*ᵥx) ≤ ω*NormalGram.Seed0.length x)
    (hz : ∀ i k, ‖z i k‖ ≤ 1)
    (horder : 24*ω^2 ≤ L^2) (t : ℝ) :
    ‖normalCurve w z u h d p v q 2 t‖ ≤
      L*‖flatten (normalLift d v)‖*‖flatten (normalLift d q)‖^2 := by
  let A := displacement u h d p 0
  let V := normalLift d v
  let Q := normalLift d q
  let Z : P→Fin 6→ℂ := fun i k =>
    (-Complex.I)*z i k*Complex.exp
      (Complex.I*((delta A i k+t*delta Q i k : ℝ):ℂ))
  have hZ : ∀ i k, ‖Z i k‖ ≤ 1 := rotated_weight_bound z hz A Q t
  have expression := second_normal_expression w z u h d p v q t
  rw [expression]
  have bound := generic_mixed_operator w ω hω op Z hZ V Q [Q] L hL
    (by simpa using horder)
  simpa [A, V, Q, tailNorm, sq] using bound

theorem normal_order_141_691 : 24*(141/100:ℝ)^2 ≤ (691/100:ℝ)^2 := by norm_num

#print axioms normal_first_difference_bound
#print axioms normal_second_bound

run_cmd do
  for x in [``normal_first_difference_bound, ``normal_second_bound] do
    for ax in ← Lean.collectAxioms x do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference.Ray
