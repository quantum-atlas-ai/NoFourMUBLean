module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Real Fourier modes for the exact Gram matrix of the row-pair phase derivative at F6.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierNormalSpectrum

abbrev Index := Fin 6 × Fin 6

/-- Twice the cosine of 2πk/6. -/
def cosine (k : ℤ) : ℤ := ![2,1,-1,-2,-1,1] ⟨(k%6).toNat, by omega⟩

/-- Real cosine and sine modes in an integral normalization. -/
def waves : Fin 6 → Fin 6 → ℤ :=
  ![![1,1,1,1,1,1],![2,1,-1,-2,-1,1],![0,1,1,0,-1,-1],
    ![2,-1,-1,2,-1,-1],![0,1,-1,0,1,-1],![1,-1,1,-1,1,-1]]

def freq : Fin 6 → ℤ := ![0,1,1,2,2,3]
def sizeSq : Fin 6 → ℤ := ![6,12,4,12,4,6]
def mode (m p : Index) : ℤ := waves m.1 p.1 * waves m.2 p.2
def eigen (m : Index) : ℤ := 12-6*cosine (freq m.1 * freq m.2)
def weight (m : Index) : ℤ := (144/(sizeSq m.1 * sizeSq m.2))*(eigen m-6)

/-- Twice the real Gram matrix obtained by taking each unordered row pair once. -/
def gram (p q : Index) : ℤ :=
  if p.1 = q.1 then (if p.2 = q.2 then 10 else -2)
  else -cosine (((p.1:ℤ)-q.1)*((p.2:ℤ)-q.2))

/-- The shift by six on the diagonal, multiplied by the common projector denominator. -/
def difference (p q : Index) : ℤ := 144*(gram p q - if p = q then 6 else 0)

private def rowCheck (i : Fin 6) : Prop := ∀ j a b : Fin 6,
    difference (i,j) (a,b) = ∑ m : Index, weight m * mode m (i,j) * mode m (a,b)
private instance (i : Fin 6) : Decidable (rowCheck i) := by
  unfold rowCheck
  infer_instance

private theorem r0 : rowCheck 0 := by decide +kernel
private theorem r1 : rowCheck 1 := by decide +kernel
private theorem r2 : rowCheck 2 := by decide +kernel
private theorem r3 : rowCheck 3 := by decide +kernel
private theorem r4 : rowCheck 4 := by decide +kernel
private theorem r5 : rowCheck 5 := by decide +kernel

/-- The shifted Gram matrix resolves into 36 explicit rank-one real Fourier modes. -/
theorem resolution (p q : Index) :
    difference p q = ∑ m : Index, weight m * mode m p * mode m q := by
  obtain ⟨i,j⟩ := p
  fin_cases i
  · exact r0 j q.1 q.2
  · exact r1 j q.1 q.2
  · exact r2 j q.1 q.2
  · exact r3 j q.1 q.2
  · exact r4 j q.1 q.2
  · exact r5 j q.1 q.2

private theorem signs : ∀ m : Index, eigen m ≠ 0 → 0 ≤ weight m := by decide +kernel

private theorem outer_sum (v : Index → ℝ) :
    (∑ m : Index, (weight m:ℝ)*(∑ p, (mode m p:ℝ)*v p)^2) =
      ∑ p : Index, ∑ q : Index, v p*(difference p q : ℝ)*v q := by
  calc _ = ∑ m : Index, ∑ p : Index, ∑ q : Index,
          v p*((weight m:ℝ)*(mode m p:ℝ)*(mode m q:ℝ))*v q := by
            apply Finset.sum_congr rfl
            intro m _
            simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            apply Finset.sum_congr rfl
            intro q _
            ring
       _ = ∑ p : Index, ∑ q : Index, ∑ m : Index,
          v p*((weight m:ℝ)*(mode m p:ℝ)*(mode m q:ℝ))*v q := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.sum_comm]
       _ = _ := by
            apply Finset.sum_congr rfl
            intro p _
            apply Finset.sum_congr rfl
            intro q _
            rw [resolution]
            push_cast
            rw [Finset.mul_sum,Finset.sum_mul]

/-- On the complement of the zero modes the doubled Gram form has lower bound six. -/
theorem normal_bound (v : Index → ℝ)
    (normal : ∀ m : Index, eigen m=0 → ∑ p, (mode m p:ℝ)*v p = 0) :
    6*(∑ p, (v p)^2) ≤ ∑ p : Index, ∑ q : Index, v p*(gram p q:ℝ)*v q := by
  have h : 0 ≤ ∑ m : Index, (weight m:ℝ)*(∑ p, (mode m p:ℝ)*v p)^2 := by
    apply Finset.sum_nonneg
    intro m _
    by_cases zero : eigen m = 0
    · rw [normal m zero]; simp
    · exact mul_nonneg (by exact_mod_cast signs m zero) (sq_nonneg _)
  rw [outer_sum] at h
  have each (p q : Index) : v p*(difference p q:ℝ)*v q =
      144*(v p*(gram p q:ℝ)*v q) - (if q=p then 864*(v p)^2 else 0) := by
    by_cases eqn : q=p
    · subst q
      simp [difference]
      ring
    · simp [difference,eqn,Ne.symm eqn]
      ring
  simp_rw [each,Finset.sum_sub_distrib,← Finset.mul_sum] at h
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  rw [← Finset.mul_sum] at h
  linarith

#print axioms resolution
#print axioms normal_bound
run_cmd do
  for n in #[``resolution,``normal_bound] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.FourierNormalSpectrum
