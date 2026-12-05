import KernelAtlas.Trig
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFourierCharacters
import Lean.Util.CollectAxioms

/-! The published rational Taylor evaluator provides the four phases and their final character rounding. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.FourierPhaseGrid
open NoFourMUBs.KernelAtlas QatlibOpenQuestions.MUB6.SeedAtlas.Laurent

/-- Real and imaginary rational coordinates prior to conversion to complex numbers. -/
abbrev Pair := ℚ × ℚ

/-- Complex value of rational coordinates. -/
noncomputable def value (z : Pair) : ℂ := (z.1:ℂ)+(z.2:ℂ)*Complex.I

/-- Convert two fixed-point integer coordinates to exact rational coordinates. -/
def decode (z : ℤ × ℤ) (p : ℕ) : Pair := ((z.1:ℚ)/2^p,(z.2:ℚ)/2^p)

/-- Exact complex multiplication on rational coordinates. -/
def times (z w : Pair) : Pair := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)

/-- Positive powers use exact rational multiplication. -/
def power (z : Pair) : ℕ → Pair
  | 0 => (1,0)
  | n+1 => times (power z n) z

/-- Negative frequencies conjugate the computed positive power. -/
def signed (z : Pair) : ℤ → Pair
  | .ofNat n => power z n
  | .negSucc n => let v := power z (n+1); (v.1,-v.2)

/-- The dyadic approximation from the original 26-term angular Taylor program. -/
def base (x : ℚ) : Pair := decode (cisRound x 26 34) 34

/-- Multiply the first two and last two signed factors before rounding. -/
def product (x : Fin 4 → ℚ) (k : Key) : Pair :=
  times (times (signed (base (x 0)) k.1) (signed (base (x 1)) k.2.1))
    (times (signed (base (x 2)) k.2.2.1) (signed (base (x 3)) k.2.2.2))

/-- One final nearest-grid rounding to 50 fractional bits. -/
def rounded (x : Fin 4 → ℚ) (k : Key) : Pair :=
  let z := product x k
  decode (rnd z.1 50,rnd z.2 50) 50

private theorem value_decode (z : ℤ × ℤ) (p : ℕ) :
    value (decode z p) = ((z.1:ℂ)+(z.2:ℂ)*Complex.I)/2^p := by
  simp only [value, decode, Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  ring

private theorem times_value (z w : Pair) : value (times z w) = value z * value w := by
  unfold value times
  push_cast
  linear_combination -(z.2 : ℂ)*(w.2 : ℂ)*Complex.I_sq

private theorem power_value (z : Pair) (n : ℕ) : value (power z n) = value z ^ n := by
  induction n with
  | zero => simp [power,value]
  | succ n ih => rw [power,times_value,ih,pow_succ]

private theorem signed_value (z : Pair) (n : ℤ) :
    value (signed z n) = signedPower (value z) n := by
  cases n with
  | ofNat n => exact power_value z n
  | negSucc n =>
    rw [signedPower, ← power_value]
    simp [signed,value]

/-- The exact product implemented on rational coordinates has the four-mode analytic interpretation. -/
theorem product_value (x : Fin 4 → ℚ) (k : Key) :
    value (product x k) = phaseProduct (fun j => value (base (x j))) k := by
  simp only [product,times_value,signed_value,phaseProduct]

private theorem base_error (x : ℚ) (hx : |(x:ℝ)| ≤ 4) :
    ‖Complex.exp ((x:ℝ)*Complex.I) - value (base x)‖ ≤ 3/2^35 := by
  rw [base,value_decode]
  have scale : |(x:ℝ)|/(26+1) ≤ 1/2 := by linarith
  have h := cisRound_spec x 26 34 (by norm_num at scale ⊢; exact scale)
  apply h.trans
  have estimate := pow_le_pow_left₀ (abs_nonneg (x:ℝ)) hx 26
  simp only [cisRem,Rat.cast_mul,Rat.cast_div,Rat.cast_abs,Rat.cast_pow,Rat.cast_natCast,
    Rat.cast_ofNat]
  norm_num [Nat.factorial] at estimate ⊢
  linarith

private theorem final_error (x : Fin 4 → ℚ) (k : Key) :
    ‖value (product x k)-value (rounded x k)‖ ≤ 1/2^50 := by
  let z := product x k
  have h : value z-value (rounded x k) =
      (((z.1:ℝ)-(rnd z.1 50:ℝ)/2^50:ℝ):ℂ) +
        (((z.2:ℝ)-(rnd z.2 50:ℝ)/2^50:ℝ):ℂ)*Complex.I := by
    change value z-value (decode (rnd z.1 50, rnd z.2 50) 50) = _
    rw [value_decode]
    unfold value
    push_cast
    ring
  rw [show product x k = z from rfl,h]
  apply (norm_le_abs_re_add_abs_im' _ _).trans
  have a := rnd_err z.1 50
  have b := rnd_err z.2 50
  linarith

/-- The exact rational character table approximates the true angular input, uniformly in every released mode. -/
theorem error (x : Fin 4 → ℚ) (hx : ∀ i, |(x i:ℝ)| ≤ 4) (k : Key) (small : degree k ≤ 16) :
    ‖(radian (fun j => (x j:ℝ))).atKey k - value (rounded x k)‖ ≤ 1/2^29 := by
  apply rounded_character _ (fun i => value (base (x i))) _ _ (fun i => base_error _ (hx i)) small
  rw [← product_value]
  exact final_error x k

#print axioms error
run_cmd do
  for ax in ← Lean.collectAxioms ``error do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.FourierPhaseGrid
