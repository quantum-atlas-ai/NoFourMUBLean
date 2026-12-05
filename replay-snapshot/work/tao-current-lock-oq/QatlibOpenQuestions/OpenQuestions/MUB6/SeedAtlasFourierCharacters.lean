module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Propagate the four seed angle approximation errors to every signed Fourier character.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.Laurent

/-- A negative frequency uses the conjugate of the positive power of the approximate phase. -/
noncomputable def signedPower (z : ℂ) : ℤ → ℂ
  | .ofNat n => z^n
  | .negSucc n => star (z^(n+1))

/-- Total number of phase factors in a mode. -/
def degree (k : Key) : ℕ := k.1.natAbs+k.2.1.natAbs+k.2.2.1.natAbs+k.2.2.2.natAbs

/-- Exact product prior to the final rounding of the complex character. -/
noncomputable def phaseProduct (a : Fin 4 → ℂ) (k : Key) : ℂ :=
  (signedPower (a 0) k.1 * signedPower (a 1) k.2.1) *
  (signedPower (a 2) k.2.2.1 * signedPower (a 3) k.2.2.2)

private def Bounded (K : ℝ) (z a : ℂ) : Prop := ‖z‖ = 1 ∧ ‖z-a‖ ≤ K-1

private theorem bounded_mul {K L : ℝ} {z a w b : ℂ} (h : Bounded K z a) (g : Bounded L w b) :
    Bounded (K*L) (z*w) (a*b) := by
  obtain ⟨hz, he⟩ := h
  obtain ⟨hw, hf⟩ := g
  constructor
  · rw [norm_mul,hz,hw,one_mul]
  · have ha : ‖a‖ ≤ K := by
      calc ‖a‖ = ‖(a-z)+z‖ := by rw [sub_add_cancel]
           _ ≤ ‖a-z‖+‖z‖ := norm_add_le _ _
           _ ≤ K := by rw [norm_sub_rev a z,hz]; linarith
    have hk : 0 ≤ K := (norm_nonneg _).trans ha
    calc ‖z*w-a*b‖ = ‖(z-a)*w+a*(w-b)‖ := by congr 1; ring
         _ ≤ ‖(z-a)*w‖+‖a*(w-b)‖ := norm_add_le _ _
         _ ≤ (K-1)+K*(L-1) := by
           rw [norm_mul,norm_mul,hw,mul_one]
           exact add_le_add he ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
             (mul_le_mul_of_nonneg_left hf hk))
         _ = _ := by ring

private theorem bounded_pow {K : ℝ} {z a : ℂ} (h : Bounded K z a) (n : ℕ) :
    Bounded (K^n) (z^n) (a^n) := by
  induction n with
  | zero => simp [Bounded]
  | succ n ih => simpa only [pow_succ] using bounded_mul ih h

private theorem bounded_signed {K : ℝ} {z a : ℂ} (h : Bounded K z a) (n : ℤ) :
    Bounded (K^n.natAbs) (signedPower z n) (signedPower a n) := by
  cases n with
  | ofNat n => exact bounded_pow h n
  | negSucc n =>
    obtain ⟨hu,hv⟩ := bounded_pow h (n+1)
    constructor
    · simpa [signedPower, Complex.star_def] using hu
    · change ‖star (z^(n+1))-star (a^(n+1))‖ ≤ _
      rw [← star_sub,Complex.star_def,Complex.norm_conj]
      exact hv

private theorem signed_eq (x : ℝ) (n : ℤ) :
    Complex.exp (((n:ℂ)*x)*Complex.I) = signedPower (Complex.exp ((x:ℂ)*Complex.I)) n := by
  cases n with
  | ofNat n => simpa [signedPower,mul_assoc] using Complex.exp_nat_mul ((x:ℂ)*Complex.I) n
  | negSucc n =>
    rw [signedPower,← Complex.exp_nat_mul, Complex.star_def, ← Complex.exp_conj]
    congr 1
    push_cast
    simp [mul_assoc]
    ring

/-- Each original angular Fourier character is exactly the product of its four signed factors. -/
theorem character_product (x : Fin 4 → ℝ) (k : Key) :
    (radian x).atKey k = phaseProduct (fun j => Complex.exp ((x j:ℂ)*Complex.I)) k := by
  unfold phaseProduct
  simp_rw [← signed_eq]
  change Complex.exp ((arg x k:ℂ)*Complex.I) = _
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold arg
  push_cast
  ring

/-- Four errors of at most 3/2^35 and one rounding at 50 bits meet the uniform mode tolerance. -/
theorem rounded_character (x : Fin 4 → ℝ) (a : Fin 4 → ℂ) (k : Key) (b : ℂ)
    (h : ∀ j, ‖Complex.exp ((x j:ℂ)*Complex.I) - a j‖ ≤ 3/2^35) (small : degree k ≤ 16)
    (rounding : ‖phaseProduct a k-b‖ ≤ 1/2^50) :
    ‖(radian x).atKey k-b‖ ≤ 1/2^29 := by
  let K : ℝ := 1+3/2^35
  have one (j : Fin 4) : Bounded K (Complex.exp ((x j:ℂ)*Complex.I)) (a j) := by
    constructor
    · simp [Complex.norm_exp]
    · simpa [K] using h j
  have four := bounded_mul
    (bounded_mul (bounded_signed (one 0) k.1) (bounded_signed (one 1) k.2.1))
    (bounded_mul (bounded_signed (one 2) k.2.2.1) (bounded_signed (one 3) k.2.2.2))
  have prod_error : ‖(radian x).atKey k-phaseProduct a k‖ ≤ K^(degree k)-1 := by
    rw [character_product]
    simpa only [phaseProduct,degree,pow_add,mul_assoc] using four.2
  have pk : K^(degree k) ≤ K^16 := pow_le_pow_right₀ (by norm_num [K]) small
  have exact_bound : K^16-1+(1:ℝ)/2^50 ≤ 1/2^29 := by norm_num [K]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (phaseProduct a k) _).trans
    ((add_le_add prod_error rounding).trans ((add_le_add (sub_le_sub_right pk 1) (le_refl ((1:ℝ)/2^50))).trans exact_bound))

#print axioms rounded_character
run_cmd do
  for ax in ← Lean.collectAxioms ``rounded_character do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.Laurent
