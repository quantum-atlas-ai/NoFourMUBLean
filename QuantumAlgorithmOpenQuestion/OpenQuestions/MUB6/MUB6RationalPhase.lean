import QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.MUB6PhaseEnclosure.MUB6PhaseEnclosure
import Mathlib.Data.Rat.Cast.Order
open QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck

namespace QuantumAlgorithm.MUB6Phase.Exact
abbrev QComplex := ℚ × ℚ

def qadd (a b : QComplex) : QComplex := (a.1+b.1,a.2+b.2)
def qmul (a b : QComplex) : QComplex :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def qscale (q : ℚ) (a : QComplex) : QComplex := (q*a.1,q*a.2)
noncomputable def cast (a : QComplex) : ℂ := ⟨a.1,a.2⟩

theorem cast_add (a b : QComplex) : cast (qadd a b) = cast a + cast b := by
  apply Complex.ext <;> simp [cast,qadd]
theorem cast_mul (a b : QComplex) : cast (qmul a b) = cast a * cast b := by
  apply Complex.ext <;> simp [cast,qmul,Complex.mul_re,Complex.mul_im]
theorem cast_scale (q : ℚ) (a : QComplex) : cast (qscale q a) = (q : ℂ)*cast a := by
  apply Complex.ext <;> simp [cast,qscale,Complex.mul_re,Complex.mul_im]

def qpow (a : QComplex) : ℕ → QComplex
  | 0 => (1,0)
  | n+1 => qmul (qpow a n) a

theorem cast_pow (a : QComplex) (n : ℕ) : cast (qpow a n) = cast a ^ n := by
  induction n with
  | zero => apply Complex.ext <;> simp [qpow,cast]
  | succ n ih => rw [qpow,cast_mul,ih,pow_succ]

def qseries (x : ℚ) : ℕ → QComplex
  | 0 => (0,0)
  | n+1 => qadd (qseries x n) (qscale ((n.factorial : ℚ)⁻¹) (qpow (0,x) n))

theorem cast_series (x : ℚ) (n : ℕ) :
    cast (qseries x n) = ∑ m ∈ Finset.range n,
      (Complex.I * ((x : ℝ) : ℂ))^m / (m.factorial : ℂ) := by
  have hx : cast (0,x) = Complex.I * ((x : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [cast,Complex.mul_re,Complex.mul_im]
  induction n with
  | zero => apply Complex.ext <;> simp [qseries,cast]
  | succ n ih =>
    rw [qseries,cast_add,ih,cast_scale,cast_pow,hx,Finset.sum_range_succ]
    push_cast
    ring

def qPolynomial (x : ℚ) : QComplex := qseries x 33

theorem cast_polynomial (x : ℚ) : cast (qPolynomial x) = polynomial32 (x : ℝ) :=
  cast_series x 33

end QuantumAlgorithm.MUB6Phase.Exact
