module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedHigherJets
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# Fourth and fifth jets of the released quadratic phase predictor in the first center's true projection
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric Polynomial
namespace QatlibOpenQuestions.MUB6.SeedAtlas.HigherJets
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 StoredJacobian GramVariation ProjectedPredictor PredictorJets
open ForcedCompletion.Seed0 (actualH)
open NormalGram.Seed0 (canonicalLeft)
open ExactCenterGram (normalJac)
open MatchedPhaseError (flatten)

noncomputable def stepWeights (z : P → Fin 6 → ℂ) (A B : Phase) (t : ℝ) (i : P) (k : Fin 6) : ℂ :=
  z i k * Complex.exp (Complex.I*(((delta A i k:ℝ):ℂ)*t+(delta B i k:ℂ)*(t:ℂ)^2/2))

noncomputable def rotate (z : P → Fin 6 → ℂ) (i : P) (k : Fin 6) : ℂ := Complex.I*z i k

theorem step_norm (z : P → Fin 6 → ℂ) (hz : ∀ i k, ‖z i k‖ ≤ 1) (A B : Phase) (t : ℝ) (i : P) (k : Fin 6) :
    ‖stepWeights z A B t i k‖ ≤ 1 := by
  have e : (delta A i k:ℂ)*(t:ℂ)+(delta B i k:ℂ)*(t:ℂ)^2/2 = ((delta A i k*t+delta B i k*t^2/2:ℝ):ℂ) := by push_cast; rfl
  have im (y : ℝ) : ‖Complex.exp (Complex.I*(y:ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  rw [stepWeights,e,norm_mul,im,mul_one]
  exact hz i k

private theorem rotated (z : P → Fin 6 → ℂ) (hz : ∀ i k, ‖z i k‖ ≤ 1) (i : P) (k : Fin 6) :
    ‖rotate z i k‖ ≤ 1 := by simpa [rotate,norm_mul] using hz i k

private theorem speed (A B : Phase) (t : ℝ) (i : P) (k : Fin 6) :
    delta (A+t • B) i k = delta A i k+t*delta B i k := by
  simp only [delta,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem raw_row (W : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (A B : Phase) (n : Fin 6) (t : ℝ) :
    projected W z (delta A) (delta B) n t = project W (fun i => row (z i) (delta A i) (delta B i) n t) := rfl

set_option maxHeartbeats 1000000 in
theorem fourth_formula (W : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (A B : Phase) (t : ℝ) :
    let S := A+t • B
    let Z := stepWeights z A B t
    projected W z (delta A) (delta B) 4 t =
      project W (mixed Z S S [S,S]) - (3:ℝ) • project W (mixed Z B B []) -
        (6:ℝ) • project W (mixed (rotate Z) S S [B]) := by
  dsimp only
  rw [raw_row,←map_smul,←map_smul,←map_sub,←map_sub]
  apply congrArg (project W)
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,Complex.real_smul,mixed,bilinear,PredictorJets.row]
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have c4 (b : ℂ) : coeff b 4 = X^4-C (3*b^2)-C (6*Complex.I*b)*X^2 := rfl
  simp only [term,c4,
    Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    stepWeights,rotate,factors,speed]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
theorem fifth_formula (W : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (A B : Phase) (t : ℝ) :
    let S := A+t • B
    let Z := stepWeights z A B t
    projected W z (delta A) (delta B) 5 t =
      (10:ℝ) • project W (mixed Z S S [S,B]) + project W (mixed (rotate Z) S S [S,S,S]) -
        (15:ℝ) • project W (mixed (rotate Z) B B [S]) := by
  dsimp only
  rw [raw_row,←map_smul,←map_smul,←map_add,←map_sub]
  apply congrArg (project W)
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Complex.real_smul,mixed,bilinear,PredictorJets.row]
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have c5 (b : ℂ) : coeff b 5 = C (10*b)*X^3+C Complex.I*X^5-C (15*Complex.I*b^2)*X := rfl
  simp only [term,c5,
    Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_X,stepWeights,rotate,factors,speed]
  push_cast
  ring

#print axioms fifth_formula
run_cmd do
  for n in [``fourth_formula,``fifth_formula] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.HigherJets
