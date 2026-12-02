module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentArithmetic
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStrictPolynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! The strict-seed discriminant as a finite Fourier series of the four actual radian phases.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.Laurent

def basis : Fin 4 → Key := ![(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
def variableTerm (i : Fin 4) : Terms := [(basis i,1)]
def sqNorm (p : Terms) : Terms := mul p (conj p)

def discriminant : Terms :=
  let p := variableTerm
  let s := neg (plus (plus (constant 1) (p 0)) (p 1))
  let t := neg (plus (plus (constant 1) (p 2)) (p 3))
  let b := neg (plus (plus (constant 1) (mul (p 2) (conj (p 0)))) (mul (p 3) (conj (p 1))))
  let x := sqNorm s
  let y := sqNorm t
  let z := sqNorm b
  let q := plus (plus x y) z
  let j0 := mul (mul s b) (conj t)
  let j := plus j0 (conj j0)
  let g := plus (minus (constant 27) (mul (constant 3) q)) j
  let eta := plus (minus (constant 9) q) j
  let chi := plus (minus (minus (plus (plus (mul x y) (mul x z)) (mul y z)) (mul (mul x y) z))
    (mul (minus q (constant 9)) (minus q (constant 18)))) (mul (minus q (constant 15)) j)
  minus (mul (mul (mul (constant 4) g) g) eta) (mul chi chi)

private theorem mul_star (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  apply Complex.ext <;> simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

private theorem sum_star (z : ℂ) : z + star z = ((2*z.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp
  ring

private theorem var_eval (χ : Character) (i : Fin 4) : eval χ (variableTerm i) = χ.atKey (basis i) := by
  simp [eval,variableTerm]

/-- The sparse circuit evaluates to exactly the released real discriminant at character values. -/
theorem discriminant_eval (χ : Character) :
    eval χ discriminant = (Affine.strictR (fun i => χ.atKey (basis i)) : ℂ) := by
  simp only [discriminant,sqNorm,minus_eval,plus_eval,mul_eval,conj_eval,neg_eval,constant_eval,var_eval]
  simp only [mul_star,sum_star,Affine.strictR]
  push_cast
  ring

noncomputable def arg (x : Fin 4 → ℝ) (k : Key) : ℝ :=
  (k.1:ℝ)*x 0+(k.2.1:ℝ)*x 1+(k.2.2.1:ℝ)*x 2+(k.2.2.2:ℝ)*x 3

/-- Fourier character of an actual four-tuple of real phases. -/
noncomputable def radian (x : Fin 4 → ℝ) : Character where
  atKey k := Complex.exp ((arg x k : ℂ)*Complex.I)
  zeroKey := by simp [arg]
  sumKey a b := by
    have h : arg x (a+b) = arg x a+arg x b := by simp [arg]; ring
    rw [h,Complex.ofReal_add,add_mul,Complex.exp_add]
  negKey a := by
    have h : arg x (-a) = -arg x a := by simp [arg]; ring
    rw [h,Complex.ofReal_neg,Complex.star_def,← Complex.exp_conj]
    simp

/-- Equality on all phase inputs, without restricting any of them to a sampled grid. -/
theorem expansion (x : Fin 4 → ℝ) :
    eval (radian x) discriminant = (Affine.strictR (fun i => Complex.exp ((x i:ℂ)*Complex.I)) : ℂ) := by
  have h : ∀ i, (radian x).atKey (basis i) = Complex.exp ((x i:ℂ)*Complex.I) := by
    intro i
    fin_cases i <;> simp [radian,arg,basis]
  simpa only [h] using discriminant_eval (radian x)

#print axioms expansion
run_cmd do
  for ax in ← Lean.collectAxioms ``expansion do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.Laurent
