import MUB6Joint.PilotBox.ProjectedTensorBox
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedHigherJets
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.PhysicalTensorChannel
open Matrix TangentArithmetic
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (Phase)
open ExactCenterGram (pack weighted component)
open HigherJets (packLinear project)
open StoredJacobian (P rows rowIndex isImag)

/-- Physical product of two entries of the same column, using the frozen upper-row order. -/
noncomputable def products (H : Matrix (Fin 6) (Fin 6) ℂ) (p : P) (k : Fin 6) : ℂ :=
  H (rows p).1 k * star (H (rows p).2 k)

/-- Exchanging the real and imaginary halves retains the original Gram row index. -/
def swapChannel (p : Fin 30) : Fin 30 := ⟨(p.val+15)%30, Nat.mod_lt _ (by decide)⟩

private theorem sameRow : ∀ p : Fin 30, rowIndex (swapChannel p) = rowIndex p := by decide +kernel
private theorem flipChannel : ∀ p : Fin 30, isImag (swapChannel p) = !(isImag p) := by decide +kernel

/-- Select the checked first-derivative weight corresponding to a power of the imaginary unit. -/
def sample (e : Fin 4) (p : Fin 30) : Fin 30 := if e.val % 2 = 0 then swapChannel p else p

/-- Sign by which that checked weight must be multiplied. -/
def sign (e : Fin 4) (p : Fin 30) : ℤ :=
  if e = 0 then (if p.val < 15 then 1 else -1)
  else if e = 1 then 1
  else if e = 2 then (if p.val < 15 then -1 else 1)
  else -1

private theorem channel (H : Matrix (Fin 6) (Fin 6) ℂ) (e : Fin 4) (p : Fin 30) (k : Fin 6) :
    pack (fun i => Complex.I^e.val * products H i k) p =
      (sign e p : ℝ)*weighted H (sample e p) k := by
  have r := sameRow p
  have c := flipChannel p
  by_cases lo : p.val < 15
  · have w : isImag p = false := by simp [isImag, lo]
    have hi : isImag (swapChannel p) = true := by simpa only [w, Bool.not_false] using c
    fin_cases e <;> simp [pack, weighted, component, products, sample, sign, r, w, hi, lo,
      Complex.mul_re, Complex.mul_im, pow_succ]
  · have w : isImag p = true := by simp [isImag, lo]
    have hi : isImag (swapChannel p) = false := by simpa only [w, Bool.not_true] using c
    fin_cases e <;> simp [pack, weighted, component, products, sample, sign, r, w, hi, lo,
      Complex.mul_re, Complex.mul_im, pow_succ]

/-- Pack an actual higher Gram row as the signed real combination of the checked source weights. -/
theorem packed (H : Matrix (Fin 6) (Fin 6) ℂ) (e : Fin 4) (g : P → Fin 6 → ℝ) (p : Fin 30) :
    pack (fun i => ∑ k, (Complex.I^e.val * products H i k) * (g i k : ℂ)) p =
      ∑ k, (sign e p : ℝ)*g (rowIndex p) k*weighted H (sample e p) k := by
  let f (k : Fin 6) (i : P) := Complex.I^e.val * products H i k
  have real_mul : (fun i => ∑ k, (f k i) * (g i k : ℂ)) =
      ∑ k, (fun i => (g i k : ℝ) • f k i) := by
    funext i
    simp only [Finset.sum_apply, Complex.real_smul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  change pack (fun i => ∑ k, f k i * (g i k : ℂ)) p = _
  rw [real_mul]
  change (packLinear (∑ k, fun i => g i k • f k i)) p = _
  rw [map_sum]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have entry : pack (fun i => g i k • f k i) p = g (rowIndex p) k * pack (f k) p := by
    cases hp : isImag p <;> simp [pack, hp, Complex.real_smul, Complex.mul_re, Complex.mul_im]
  change pack (fun i => g i k • f k i) p = _
  rw [entry]
  have h := channel H e p k
  change pack (f k) p = _ at h
  rw [h]
  ring

#print axioms packed
run_cmd do
  for ax in ← Lean.collectAxioms ``packed do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PhysicalTensorChannel
