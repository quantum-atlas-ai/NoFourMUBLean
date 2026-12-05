from pathlib import Path
import json
t=Path(__file__).resolve().parent;d=t/'pilot-signed-physical';src=d/'MUB6Joint/SideSigns/Spectrum.lean';v=json.loads((d/'original-sign-data.json').read_bytes())
keys=',\n    '.join('('+', '.join(map(str,k))+')' for k in v['modes4'])
s='''import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentDiscriminant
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
  ![KEYS]

private def tones : Terms := List.ofFn fun i => (modeKey i, (1 : ℤ))

private def signaturePoly : Terms :=
  let a := variableTerm 0
  let b := variableTerm 1
  let c := variableTerm 2
  let d := variableTerm 3
  let even := plus (plus (mul a d) b) c
  let odd := plus (plus (mul b c) a) d
  let det := minus even odd
  mul (mul (plus even odd) (mul det det)) (conj (mul (mul a b) (mul c d)))

/-- Permanent times squared determinant times conjugate entry product in the four free coordinates. -/
noncomputable def dephasedSignature (v : Fin 4 → ℂ) : ℂ :=
  let even := v 0*v 3+v 1+v 2
  let odd := v 1*v 2+v 0+v 3
  (even+odd)*(even-odd)^2 * star ((v 0*v 1)*(v 2*v 3))

private theorem skew_coefficients : minus signaturePoly (conj signaturePoly) =
    minus tones (conj tones) := by decide +kernel

private theorem poly_value (χ : Character) : eval χ signaturePoly =
    dephasedSignature (fun i => χ.atKey (basis i)) := by
  have var (i : Fin 4) : eval χ (variableTerm i) = χ.atKey (basis i) := by simp [eval,variableTerm]
  simp only [signaturePoly,dephasedSignature,mul_eval,plus_eval,minus_eval,conj_eval,var,pow_two]

/-- All twenty-four sine modes are evaluated at the actual four real phase angles. -/
theorem spectrum (x : Fin 4 → ℝ) :
    (dephasedSignature (fun i => Complex.exp ((x i:ℂ)*Complex.I))).im =
      ∑ i : Fin 24, Real.sin (arg x (modeKey i)) := by
  let χ := radian x
  have var (i : Fin 4) : χ.atKey (basis i) = Complex.exp ((x i:ℂ)*Complex.I) := by
    fin_cases i <;> simp [χ,radian,arg,basis]
  have hv := congrArg (eval χ) skew_coefficients
  simp only [minus_eval, conj_eval] at hv
  have him := congrArg Complex.im hv
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im] at him
  have same : (eval χ signaturePoly).im = (eval χ tones).im := by linarith only [him]
  rw [poly_value] at same
  simp only [var] at same
  rw [same]
  simp [tones, eval, List.map_ofFn, List.sum_ofFn, Complex.im_sum, χ, radian, Complex.exp_ofReal_mul_I_im,
    Function.comp_def]

#print axioms spectrum
run_cmd do
  for ax in ← Lean.collectAxioms ``spectrum do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.SideSigns
'''
src.write_text(s.replace('KEYS',keys))
