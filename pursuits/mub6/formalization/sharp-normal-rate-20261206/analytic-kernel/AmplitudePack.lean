import MUB6Joint.WeightedMonomialSum
import MUB6Joint.ScalarNormalPhaseJets
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedPredictor
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedVariation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open Matrix

namespace QatlibOpenQuestions.MUB6.SeedAtlas.SharpAmplitudeLine

open StoredJacobian
open ProjectedPredictor (Coefficients Directions Normal coordinate projected)
open ExactCenterGram (pack)
open NormalGram.Seed0 (Op energy length length_nonneg square_length
  length_complex_re_im weighted_monomial_taylor_bound)

/-- The real and imaginary coordinates of a physical row are adjacent blocks,
not interleaved coordinates. -/
abbrev realRow (p : P) : Fin 30 := Fin.castAdd 15 p
abbrev imagRow (p : P) : Fin 30 := Fin.natAdd 15 p

/-- Row-major order on the original fifteen by six physical phasors. -/
def phasorOrder : P × Fin 6 ≃ Fin 90 := finProdFinEquiv

def phasorIndex (p : P) (k : Fin 6) : Fin 90 := phasorOrder (p, k)

def phasorPair (i : Fin 90) : P × Fin 6 := phasorOrder.symm i

theorem phasorIndex_val : ∀ p : P, ∀ k : Fin 6,
    (phasorIndex p k).val = 6 * p.val + k.val := by decide +kernel

theorem phasorPair_index (p : P) (k : Fin 6) :
    phasorPair (phasorIndex p k) = (p, k) := by
  simp [phasorPair, phasorIndex]

theorem rowIndex_realRow : ∀ p : P, rowIndex (realRow p) = p := by decide +kernel
theorem rowIndex_imagRow : ∀ p : P, rowIndex (imagRow p) = p := by decide +kernel
theorem isImag_realRow : ∀ p : P, isImag (realRow p) = false := by decide +kernel
theorem isImag_imagRow : ∀ p : P, isImag (imagRow p) = true := by decide +kernel

theorem pack_realRow (x : P → ℂ) (p : P) :
    pack x (realRow p) = (x p).re := by
  simp only [pack,isImag_realRow,Bool.false_eq_true,ite_false,rowIndex_realRow]

theorem pack_imagRow (x : P → ℂ) (p : P) :
    pack x (imagRow p) = (x p).im := by
  simp only [pack,isImag_imagRow,ite_true,rowIndex_imagRow]

/-- One matrix for each original complex `(p,k)` phasor.  Its two columns
combine the two real `W` columns belonging to that physical row. -/
noncomputable def amplitudeMatrix (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z : Coefficients) (i : Fin 90) : Matrix (Fin 21) (Fin 2) ℝ :=
  let p := (phasorPair i).1
  let k := (phasorPair i).2
  fun j => ![
    W j (realRow p) * (z p k).re + W j (imagRow p) * (z p k).im,
    -(W j (realRow p) * (z p k).im) + W j (imagRow p) * (z p k).re]

noncomputable def phasorVector (g : Coefficients) (i : Fin 90) : Fin 2 → ℝ :=
  let p := (phasorPair i).1
  let k := (phasorPair i).2
  ![(g p k).re, (g p k).im]

noncomputable def rowSums (z g : Coefficients) (p : P) : ℂ :=
  ∑ k, z p k * g p k

theorem sum_phasorIndex {α : Type*} [AddCommMonoid α] (f : Fin 90 → α) :
    (∑ i, f i) = ∑ p, ∑ k, f (phasorIndex p k) := by
  rw [← phasorOrder.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem amplitudeMatrix_mulVec_complex (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z : Coefficients) (i : Fin 90) (x : ℂ) (j : Fin 21) :
    (amplitudeMatrix W z i *ᵥ ![x.re, x.im]) j =
      W j (realRow (phasorPair i).1) *
          (z (phasorPair i).1 (phasorPair i).2 * x).re +
        W j (imagRow (phasorPair i).1) *
          (z (phasorPair i).1 (phasorPair i).2 * x).im := by
  simp [amplitudeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im]; ring

theorem amplitudeMatrix_mulVec_complex_index (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z : Coefficients) (p : P) (k : Fin 6) (x : ℂ) (j : Fin 21) :
    (amplitudeMatrix W z (phasorIndex p k) *ᵥ ![x.re, x.im]) j =
      W j (realRow p) * (z p k * x).re + W j (imagRow p) * (z p k * x).im := by
  simpa only [phasorPair_index] using
    (amplitudeMatrix_mulVec_complex W z (phasorIndex p k) x j)

theorem amplitudeMatrix_mulVec_index (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z g : Coefficients) (p : P) (k : Fin 6) (j : Fin 21) :
    (amplitudeMatrix W z (phasorIndex p k) *ᵥ phasorVector g (phasorIndex p k)) j =
      W j (realRow p) * (z p k * g p k).re +
        W j (imagRow p) * (z p k * g p k).im := by
  simpa only [phasorVector, phasorPair_index] using
    (amplitudeMatrix_mulVec_complex_index W z p k (g p k) j)

/-- Exact projected phasor decomposition.  The proof first splits the copied
`Fin 30` packing into its real and imaginary `Fin 15` blocks, then reindexes
the ninety matrices through `finProdFinEquiv`. -/
theorem packed_phasor_decomposition (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z g : Coefficients) :
    W *ᵥ pack (rowSums z g) =
      ∑ i, amplitudeMatrix W z i *ᵥ phasorVector g i := by
  funext j
  change (∑ i : Fin 30, W j i * pack (rowSums z g) i) = _
  rw [Fin.sum_univ_add (a := 15) (b := 15)]
  simp only [pack_realRow, pack_imagRow, Finset.sum_apply]
  rw [sum_phasorIndex]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [rowSums, Complex.re_sum, Complex.im_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  exact (amplitudeMatrix_mulVec_index W z g p k j).symm

theorem length_phasorVector (g : Coefficients) (i : Fin 90) :
    length (phasorVector g i) = ‖g (phasorPair i).1 (phasorPair i).2‖ := by
  simpa only [phasorVector] using
    (length_complex_re_im (g (phasorPair i).1 (phasorPair i).2))

/-- The generic weighted-monomial estimate, with the complex norm supplied by
the two real coordinates of every phasor. -/
theorem packed_length_bound (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z g : Coefficients) (a b : Fin 90 → ℝ)
    (hA : ∀ i, Op (amplitudeMatrix W z i) (a i)) (ha : ∀ i, 0 ≤ a i)
    (hg : ∀ i, ‖g (phasorPair i).1 (phasorPair i).2‖ ≤ b i) :
    length (W *ᵥ pack (rowSums z g)) ≤ ∑ i, a i * b i := by
  rw [packed_phasor_decomposition]
  apply weighted_monomial_taylor_bound (amplitudeMatrix W z) (phasorVector g) a b hA ha
  intro i
  rw [length_phasorVector]
  exact hg i

run_cmd do
  for n in [``packed_phasor_decomposition,``packed_length_bound] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.SharpAmplitudeLine
