import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentDiscriminant
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentMerge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
namespace MUB6Joint.SideSigns
open QatlibOpenQuestions.MUB6.SeedAtlas.Laurent

/-- The frequencies of the imaginary signature for a three-by-three dephased phase block. -/
def modeKey : Fin 24 → Key :=
  ![(1, -2, 0, 1),
    (1, 0, -2, 1),
    (-2, 1, 1, 0),
    (0, 1, 1, -2),
    (-1, -1, -1, 2),
    (1, 0, 1, -1),
    (1, -1, 1, 0),
    (-1, 2, -1, -1),
    (1, 1, 0, -1),
    (-2, 1, 1, -1),
    (1, -1, -2, 1),
    (0, -1, 1, 1),
    (1, 1, -1, 0),
    (1, -2, -1, 1),
    (-1, 1, 1, -2),
    (-1, 0, 1, 1),
    (-1, -1, 2, -1),
    (0, 1, -1, 1),
    (-1, 1, 0, 1),
    (2, -1, -1, -1),
    (-1, 2, 2, -1),
    (0, -1, -1, 0),
    (-1, 0, 0, -1),
    (2, -1, -1, 2)]

private def tones : Terms := List.ofFn fun i => (modeKey i, (1 : ℤ))

private def signaturePoly : Terms :=
  let a := variableTerm 0
  let b := variableTerm 1
  let c := variableTerm 2
  let d := variableTerm 3
  let even := Merge.plus (Merge.plus (Merge.times a d) b) c
  let odd := Merge.plus (Merge.plus (Merge.times b c) a) d
  let det := Merge.plus even (neg odd)
  Merge.times (Merge.times (Merge.plus even odd) (Merge.times det det)) (Merge.conjugate (Merge.times (Merge.times a b) (Merge.times c d)))

/-- Permanent times squared determinant times conjugate entry product in the four free coordinates. -/
noncomputable def dephasedSignature (v : Fin 4 → ℂ) : ℂ :=
  let even := v 0*v 3+v 1+v 2
  let odd := v 1*v 2+v 0+v 3
  (even+odd)*(even-odd)^2 * star ((v 0*v 1)*(v 2*v 3))

private def skew (p : Terms) : Terms :=
  Merge.plus (Merge.order p) (neg (Merge.conjugate (Merge.order p)))

private theorem skew_eval (χ : Character) (p : Terms) :
    eval χ (skew p) = eval χ p - star (eval χ p) := by
  simp only [skew, Merge.plus_eval, neg_eval, Merge.conjugate_eval, Merge.order_eval, sub_eq_add_neg]

private theorem skew_coefficients : skew signaturePoly = skew tones := by decide +kernel

private theorem poly_value (χ : Character) : eval χ signaturePoly =
    dephasedSignature (fun i => χ.atKey (basis i)) := by
  have var (i : Fin 4) : eval χ (variableTerm i) = χ.atKey (basis i) := by simp [eval,variableTerm]
  simp only [signaturePoly,dephasedSignature,Merge.times_eval,Merge.plus_eval,neg_eval,Merge.conjugate_eval,var,pow_two,sub_eq_add_neg]

/-- All twenty-four sine modes are evaluated at the actual four real phase angles. -/
theorem spectrum (x : Fin 4 → ℝ) :
    (dephasedSignature (fun i => Complex.exp ((x i:ℂ)*Complex.I))).im =
      ∑ i : Fin 24, Real.sin (arg x (modeKey i)) := by
  let χ := radian x
  have var (i : Fin 4) : χ.atKey (basis i) = Complex.exp ((x i:ℂ)*Complex.I) := by
    fin_cases i <;> simp [χ,radian,arg,basis]
  have hv := congrArg (eval χ) skew_coefficients
  simp only [skew_eval] at hv
  have him := congrArg Complex.im hv
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im] at him
  have same : (eval χ signaturePoly).im = (eval χ tones).im := by linarith only [him]
  rw [poly_value] at same
  simp only [var] at same
  rw [same]
  unfold eval tones
  rw [List.map_ofFn, List.sum_ofFn, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [Function.comp_apply, χ, radian]
  simp

#print axioms spectrum
run_cmd do
  for ax in ← Lean.collectAxioms ``spectrum do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.SideSigns
