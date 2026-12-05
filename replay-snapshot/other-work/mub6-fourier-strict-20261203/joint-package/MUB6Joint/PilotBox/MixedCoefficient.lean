import MUB6Joint.PilotBox.ProjectedTensorBox
import MUB6Joint.PilotBox.MixedTensor
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.MixedCoefficient
open Matrix TangentArithmetic
open QatlibOpenQuestions.MUB6.SeedAtlas
open StoredJacobian (P rows rowIndex isImag)
open GramVariation (Phase delta bilinear)
open ExactCenterGram (pack weighted component)
open HigherJets (packLinear project)

/-- The two real channels of each Gram row exchange under multiplication by the imaginary unit. -/
def quarter (p : Fin 30) : Fin 30 := ⟨(p.val + 15) % 30, Nat.mod_lt _ (by decide)⟩

private theorem quarter_row : ∀ p : Fin 30, rowIndex (quarter p) = rowIndex p := by
  decide +kernel

private theorem quarter_im : ∀ p : Fin 30, isImag (quarter p) = !(isImag p) := by
  decide +kernel

/-- The exact complex products of the physical central matrix. -/
noncomputable def products (h : Matrix (Fin 6) (Fin 6) ℂ) (p : P) (k : Fin 6) : ℂ :=
  h (rows p).1 k * star (h (rows p).2 k)

/-- The signs of the real and imaginary channels in a second physical derivative. -/
def sign (p : Fin 30) : ℤ := if p.val < 15 then -1 else 1

/-- The second derivative row is the signed interchange of the checked first-derivative weights. -/
theorem packed (h : Matrix (Fin 6) (Fin 6) ℂ) (u v : Phase) (p : Fin 30) :
    pack (bilinear (fun i k => -products h i k) u v) p =
      ∑ k, (sign p : ℝ) * delta u (rowIndex p) k * delta v (rowIndex p) k * weighted h (quarter p) k := by
  let f (k : Fin 6) (i : P) := -products h i k * ((delta u i k * delta v i k : ℝ) : ℂ)
  have expand : bilinear (fun i k => -products h i k) u v = ∑ k, f k := by
    funext i
    simp only [bilinear, Finset.sum_apply, f]
  rw [expand]
  change (packLinear (∑ k, f k)) p = _
  rw [map_sum]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change pack (f k) p = _
  have qrow := quarter_row p
  have qimag := quarter_im p
  by_cases hp : p.val < 15
  · have hor : isImag p = false := by simp [isImag, hp]
    rw [hor] at qimag
    simp only [Bool.not_false] at qimag
    simp only [pack, f, hor, qimag, qrow, Bool.false_eq_true, ite_false, ite_true,
      weighted, component, products, sign, hp, Int.cast_neg, Int.cast_one,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · have hor : isImag p = true := by simp [isImag, hp]
    rw [hor] at qimag
    simp only [Bool.not_true] at qimag
    simp only [pack, f, hor, qimag, qrow, Bool.false_eq_true, ite_false, ite_true,
      weighted, component, products, sign, hp, Int.cast_one,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- Interpret a frozen integer grid as a real phase frame. -/
noncomputable def frame {n : ℕ} (g : Grid n) (d : ℤ) (j : Fin n) : Phase :=
  fun a b => (g a b j : ℝ) / (d : ℝ)

private theorem frame_delta {n : ℕ} (g : Grid n) (d : ℤ) (j : Fin n) (p : Fin 30) (k : Fin 6) :
    delta (frame g d j) (rowIndex p) k = (rowDifference g p k j : ℝ) / (d : ℝ) := by
  simp only [delta, frame, rowDifference, Int.cast_sub, sub_div]

/-- Integer products in the same ordered coordinates as the real mixed derivative. -/
def numerators {m n : ℕ} (a : Grid m) (b : Grid n) : ProjectedTensorBox.Products (m*n) :=
  fun p k j =>
    let ij := (MixedTensor.order m n).symm j
    sign p * rowDifference a p k ij.1 * rowDifference b p k ij.2

/-- Bind the integer-box tensor to the exact mixed second derivative after the physical projection. -/
theorem column {m n : ℕ} (h : Matrix (Fin 6) (Fin 6) ℂ) (inv : Inverse)
    (a : Grid m) (b : Grid n) (da db : ℤ) (hda : da ≠ 0) (hdb : db ≠ 0)
    (i : Fin m) (j : Fin n) (out : Fin 21) :
    ProjectedTensorBox.physical h inv (numerators a b) quarter (da*db) out (MixedTensor.order m n (i,j)) =
      project (TangentDefect.leftMatrix inv)
        (bilinear (fun p k => -products h p k) (frame a da i) (frame b db j)) out := by
  change _ = ∑ p, (TangentDefect.leftMatrix inv out p) *
    pack (bilinear (fun p k => -products h p k) (frame a da i) (frame b db j)) p
  simp only [ProjectedTensorBox.physical, Matrix.of_apply, packed, Finset.mul_sum, numerators,
    Equiv.symm_apply_apply, frame_delta, TangentDefect.leftMatrix, Int.cast_mul]
  have ha : (da : ℝ) ≠ 0 := by exact_mod_cast hda
  have hb : (db : ℝ) ≠ 0 := by exact_mod_cast hdb
  have hi : (inverseScale : ℝ) ≠ 0 := by norm_num [inverseScale]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
  field_simp

#print axioms column
run_cmd do
  for ax in ← Lean.collectAxioms ``column do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.MixedCoefficient
