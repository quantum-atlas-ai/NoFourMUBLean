module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoPhaseGrid
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoIntegerPhaseData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Certified integer phase table used by the full Tao sieve replay
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid

def unpack (a : ℕ → ℤ × ℤ) (q : ℚ) (k : Fin 576) : ℚ × ℚ :=
  let p := a k.val
  ((p.1 : ℚ)/q, (p.2 : ℚ)/q)

def hi := unpack highTable (10^16)
def lo := unpack integerTable (10^8)

def taxicab (p q : ℚ × ℚ) : ℚ := |p.1 - q.1| + |p.2 - q.2|
def product (p q : ℚ × ℚ) : ℚ × ℚ := (p.1*q.1-p.2*q.2, p.1*q.2+p.2*q.1)

private theorem embed_product (p q : ℚ × ℚ) : embed (product p q) = embed p * embed q := by
  apply Complex.ext <;> simp [embed, product, Complex.mul_re, Complex.mul_im]

private theorem dist_embed (p q : ℚ × ℚ) : ‖embed p - embed q‖ ≤ (taxicab p q : ℝ) := by
  have h := Complex.norm_le_abs_re_add_abs_im (embed p - embed q)
  simpa [taxicab, embed, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using h

private def accepted (k : Fin 576) : Bool := decide (
    taxicab (hi k) (0,0) ≤ 2 ∧ taxicab (hi k) (lo k) ≤ 3/(2*10^8) ∧
    taxicab (product (hi k) (hi 1)) (hi (k+1)) ≤ 4/10^16)

private def blockIndex (b j : Fin 24) : Fin 576 :=
  ⟨24*b.val + j.val, by have := b.isLt; have := j.isLt; omega⟩

private theorem block0 : ∀ j : Fin 24, accepted (blockIndex 0 j) = true := by decide +kernel
private theorem block1 : ∀ j : Fin 24, accepted (blockIndex 1 j) = true := by decide +kernel
private theorem block2 : ∀ j : Fin 24, accepted (blockIndex 2 j) = true := by decide +kernel
private theorem block3 : ∀ j : Fin 24, accepted (blockIndex 3 j) = true := by decide +kernel
private theorem block4 : ∀ j : Fin 24, accepted (blockIndex 4 j) = true := by decide +kernel
private theorem block5 : ∀ j : Fin 24, accepted (blockIndex 5 j) = true := by decide +kernel
private theorem block6 : ∀ j : Fin 24, accepted (blockIndex 6 j) = true := by decide +kernel
private theorem block7 : ∀ j : Fin 24, accepted (blockIndex 7 j) = true := by decide +kernel
private theorem block8 : ∀ j : Fin 24, accepted (blockIndex 8 j) = true := by decide +kernel
private theorem block9 : ∀ j : Fin 24, accepted (blockIndex 9 j) = true := by decide +kernel
private theorem block10 : ∀ j : Fin 24, accepted (blockIndex 10 j) = true := by decide +kernel
private theorem block11 : ∀ j : Fin 24, accepted (blockIndex 11 j) = true := by decide +kernel
private theorem block12 : ∀ j : Fin 24, accepted (blockIndex 12 j) = true := by decide +kernel
private theorem block13 : ∀ j : Fin 24, accepted (blockIndex 13 j) = true := by decide +kernel
private theorem block14 : ∀ j : Fin 24, accepted (blockIndex 14 j) = true := by decide +kernel
private theorem block15 : ∀ j : Fin 24, accepted (blockIndex 15 j) = true := by decide +kernel
private theorem block16 : ∀ j : Fin 24, accepted (blockIndex 16 j) = true := by decide +kernel
private theorem block17 : ∀ j : Fin 24, accepted (blockIndex 17 j) = true := by decide +kernel
private theorem block18 : ∀ j : Fin 24, accepted (blockIndex 18 j) = true := by decide +kernel
private theorem block19 : ∀ j : Fin 24, accepted (blockIndex 19 j) = true := by decide +kernel
private theorem block20 : ∀ j : Fin 24, accepted (blockIndex 20 j) = true := by decide +kernel
private theorem block21 : ∀ j : Fin 24, accepted (blockIndex 21 j) = true := by decide +kernel
private theorem block22 : ∀ j : Fin 24, accepted (blockIndex 22 j) = true := by decide +kernel
private theorem block23 : ∀ j : Fin 24, accepted (blockIndex 23 j) = true := by decide +kernel

/-- Every recurrence edge is checked, including the wrap. Splitting its finite
kernel computation keeps each group of 24 bounds small. -/
private theorem numeric (k : Fin 576) : taxicab (hi k) (0,0) ≤ 2 ∧ taxicab (hi k) (lo k) ≤ 3/(2*10^8) ∧
    taxicab (product (hi k) (hi 1)) (hi (k+1)) ≤ 4/10^16 := by
  let b : Fin 24 := ⟨k.val / 24, by have := k.isLt; omega⟩
  let j : Fin 24 := ⟨k.val % 24, Nat.mod_lt _ (by decide)⟩
  have split : blockIndex b j = k := by ext; dsimp [b, j, blockIndex]; omega
  have allb (v : Fin 24) : ∀ t : Fin 24, accepted (blockIndex v t) = true := by
    fin_cases v
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
    · exact block15
    · exact block16
    · exact block17
    · exact block18
    · exact block19
    · exact block20
    · exact block21
    · exact block22
    · exact block23
  have h := allb b j
  rw [split] at h
  exact of_decide_eq_true h

noncomputable def exactPhase (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * n / 576 : ℝ) : ℂ))

private theorem exact_step (n : ℕ) : exactPhase (n+1) = exactPhase n * exactPhase 1 := by
  unfold exactPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem anchor : ‖exactPhase 1 - embed (hi 1)‖ ≤ 3/10^16 := by
  have hr : taxicab (coefficients (angle 1)) (hi 1) ≤ 2 / 10^16 := by decide +kernel
  have hreal : (taxicab (coefficients (angle 1)) (hi 1) : ℝ) ≤ 2 / 10^16 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hr
    push_cast at h
    exact h
  have h := (norm_sub_le_norm_sub_add_norm_sub (exactPhase 1)
    (embed (coefficients (angle 1))) (embed (hi 1))).trans
    (add_le_add (uniform_error 1) ((dist_embed ..).trans hreal))
  linarith

private theorem high_error : ∀ (n : ℕ) (hn : n < 576),
    ‖exactPhase n - embed (hi ⟨n, hn⟩)‖ ≤ 10 * (n : ℝ)/10^16 := by
  intro n
  induction n with
  | zero =>
    intro hn
    have hz : hi 0 = (1,0) := by decide +kernel
    change ‖exactPhase 0 - embed (hi 0)‖ ≤ _
    rw [hz]
    simp [embed, exactPhase]
  | succ n ih =>
    intro hn
    have hn' : n < 576 := by omega
    let k : Fin 576 := ⟨n,hn'⟩
    have idx : k + 1 = (⟨n+1,hn⟩ : Fin 576) := by
      ext
      simp [k, Fin.add_def, Nat.mod_eq_of_lt hn]
    obtain ⟨hbound, _, hstep⟩ := numeric k
    have hb : (taxicab (hi k) (0,0) : ℝ) ≤ 2 := by exact_mod_cast hbound
    have hnk : ‖embed (hi k)‖ ≤ 2 := by
      simpa [embed] using (dist_embed (hi k) (0,0)).trans hb
    have hs' := (Rat.cast_le (K := ℝ)).mpr hstep
    push_cast at hs'
    have hs := (dist_embed (product (hi k) (hi 1)) (hi (k+1))).trans hs'
    rw [embed_product, idx] at hs
    have hu : ‖exactPhase 1‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    have hfirst : ‖(exactPhase n - embed (hi k)) * exactPhase 1‖ ≤ 10 * (n : ℝ)/10^16 := by
      rw [norm_mul, hu, mul_one]
      exact ih hn'
    have hsecond : ‖embed (hi k) * (exactPhase 1 - embed (hi 1))‖ ≤ 2 * (3/10^16) := by
      rw [norm_mul]
      exact mul_le_mul hnk anchor (norm_nonneg _) (by norm_num)
    have eqn : exactPhase (n+1) - embed (hi ⟨n+1,hn⟩) =
        (exactPhase n - embed (hi k))*exactPhase 1 +
        embed (hi k)*(exactPhase 1 - embed (hi 1)) +
        (embed (hi k)*embed (hi 1) - embed (hi ⟨n+1,hn⟩)) := by rw [exact_step]; ring
    rw [eqn]
    have total := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hfirst hsecond)) hs)
    push_cast
    linarith

/-- Every actual low-precision entry is within two integer units of its
mathematical complex exponential. No floating-point implementation is trusted. -/
theorem integer_phase_error (k : Fin 576) : ‖exactPhase k.val - embed (lo k)‖ ≤ 2/10^8 := by
  have hh := high_error k.val k.isLt
  have hc' := (Rat.cast_le (K := ℝ)).mpr (numeric k).2.1
  push_cast at hc'
  have hc := (dist_embed (hi k) (lo k)).trans hc'
  have h := (norm_sub_le_norm_sub_add_norm_sub (exactPhase k.val) (embed (hi k)) (embed (lo k))).trans
    (add_le_add hh hc)
  have hk : (k.val : ℝ) ≤ 576 := by exact_mod_cast k.isLt.le
  linarith

run_cmd
  for ax in (← Lean.collectAxioms ``integer_phase_error) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in order-576 integer phase table"
end QatlibOpenQuestions.MUB6.TaoPhaseGrid
