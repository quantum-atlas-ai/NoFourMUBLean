module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierNormalSpectrum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! The real quadratic form of the complex Fourier row Jacobian using all ordered pairs of rows.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierNormalSpectrum

/-- Twice the sine of 2πk/6 divided by the square root of three. -/
def sine (k : ℤ) : ℤ := ![0,1,1,0,-1,-1] ⟨(k%6).toNat, by omega⟩

/-- Coefficient of a row coordinate in the difference between two row variations. -/
def incidence (r : Index) (i : Fin 6) : ℤ :=
  (if r.1=i then 1 else 0) - (if r.2=i then 1 else 0)

def residue (r : Index) (j : Fin 6) : ℤ := ((r.1:ℤ)-r.2)*j
def cosineRow (r p : Index) : ℤ := incidence r p.1 * cosine (residue r p.2)
def sineRow (r p : Index) : ℤ := incidence r p.1 * sine (residue r p.2)

/-- The real part of the product of the two complex coefficients, multiplied by four. -/
def rowGram (r p q : Index) : ℤ := cosineRow r p*cosineRow r q + 3*sineRow r p*sineRow r q

private def rowForm (i : Fin 6) : Prop :=
  ∀ j a b : Fin 6, 4*gram (i,j) (a,b) = ∑ r, rowGram r (i,j) (a,b)
private instance (i : Fin 6) : Decidable (rowForm i) := by unfold rowForm; infer_instance

private theorem r0 : rowForm 0 := by decide +kernel
private theorem r1 : rowForm 1 := by decide +kernel
private theorem r2 : rowForm 2 := by decide +kernel
private theorem r3 : rowForm 3 := by decide +kernel
private theorem r4 : rowForm 4 := by decide +kernel
private theorem r5 : rowForm 5 := by decide +kernel

/-- Every entry agrees with the real Gram matrix of the ordered complex Fourier row-pair derivative. -/
theorem jacobian_gram (p q : Index) : 4*gram p q = ∑ r, rowGram r p q := by
  obtain ⟨i,j⟩ := p
  fin_cases i
  · exact r0 j q.1 q.2
  · exact r1 j q.1 q.2
  · exact r2 j q.1 q.2
  · exact r3 j q.1 q.2
  · exact r4 j q.1 q.2
  · exact r5 j q.1 q.2

noncomputable def dotRow (row : Index → Index → ℤ) (v : Index → ℝ) (r : Index) : ℝ :=
  ∑ p, (row r p:ℝ)*v p

private theorem square_pair (row : Index → Index → ℤ) (v : Index → ℝ) (r : Index) :
    (dotRow row v r)^2 = ∑ p : Index, ∑ q : Index, v p*((row r p:ℝ)*(row r q:ℝ))*v q := by
  simp only [dotRow,pow_two,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- Real and imaginary derivative rows give the same quadratic form as the doubled Fourier Gram. -/
theorem quadratic (v : Index → ℝ) :
    (∑ r, (dotRow cosineRow v r)^2 + 3*(dotRow sineRow v r)^2) =
      4*(∑ p : Index, ∑ q : Index, v p*(gram p q:ℝ)*v q) := by
  calc _ = ∑ r : Index, ∑ p : Index, ∑ q : Index, v p*(rowGram r p q:ℝ)*v q := by
            apply Finset.sum_congr rfl
            intro r _
            rw [square_pair,square_pair,Finset.mul_sum,← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.mul_sum,← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro q _
            simp only [rowGram,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
            ring
       _ = ∑ p : Index, ∑ q : Index, ∑ r : Index, v p*(rowGram r p q:ℝ)*v q := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.sum_comm]
       _ = _ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro q _
            rw [← Finset.sum_mul,← Finset.mul_sum]
            have h : (4:ℝ)*(gram p q:ℝ) = ∑ r, (rowGram r p q:ℝ) := by
              exact_mod_cast jacobian_gram p q
            rw [← h]
            ring

#print axioms quadratic
run_cmd do
  for ax in ← Lean.collectAxioms ``quadratic do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.FourierNormalSpectrum
