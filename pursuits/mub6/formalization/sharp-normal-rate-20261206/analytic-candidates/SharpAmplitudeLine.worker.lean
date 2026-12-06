import MUB6Joint.WeightedMonomialSum
import MUB6Joint.ScalarNormalPhaseJets
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedPredictor
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedVariation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Nlinarith
import Mathlib.Tactic.Omega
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

theorem phasorIndex_val (p : P) (k : Fin 6) :
    (phasorIndex p k).val = k.val + 6 * p.val := by
  rfl

theorem phasorPair_index (p : P) (k : Fin 6) :
    phasorPair (phasorIndex p k) = (p, k) := by
  simp [phasorPair, phasorIndex]

theorem rowIndex_realRow (p : P) : rowIndex (realRow p) = p := by
  ext
  exact Nat.mod_eq_of_lt p.isLt

theorem rowIndex_imagRow (p : P) : rowIndex (imagRow p) = p := by
  ext
  change (15 + p.val) % 15 = p.val
  simp [Nat.mod_eq_of_lt p.isLt]

theorem pack_realRow (x : P → ℂ) (p : P) :
    pack x (realRow p) = (x p).re := by
  have b : isImag (realRow p) = false := ite_eq_left p.isLt
  simp only [pack, b, Bool.false_eq_true, ite_false, rowIndex_realRow]

theorem pack_imagRow (x : P → ℂ) (p : P) :
    pack x (imagRow p) = (x p).im := by
  have ge : ¬(imagRow p).val < 15 := by
    change ¬15 + p.val < 15
    omega
  have b : isImag (imagRow p) = true := ite_eq_right ge
  simp only [pack, b, ite_true, rowIndex_imagRow]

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

theorem amplitudeMatrix_mulVec_complex (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z : Coefficients) (i : Fin 90) (x : ℂ) (j : Fin 21) :
    (amplitudeMatrix W z i *ᵥ ![x.re, x.im]) j =
      W j (realRow (phasorPair i).1) *
          (z (phasorPair i).1 (phasorPair i).2 * x).re +
        W j (imagRow (phasorPair i).1) *
          (z (phasorPair i).1 (phasorPair i).2 * x).im := by
  simp [amplitudeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im] <;> ring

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

/-- The Euclidean mass of the two `W` columns of one physical row. -/
noncomputable def pairEnergy (W : Matrix (Fin 21) (Fin 30) ℝ) (p : P) : ℝ :=
  ∑ j, (W j (realRow p)) ^ 2 + (W j (imagRow p)) ^ 2

noncomputable def amplitudeBound (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z : Coefficients) (i : Fin 90) : ℝ :=
  ‖z (phasorPair i).1 (phasorPair i).2‖ * Real.sqrt (pairEnergy W (phasorPair i).1)

theorem pairEnergy_nonneg (W : Matrix (Fin 21) (Fin 30) ℝ) (p : P) :
    0 ≤ pairEnergy W p :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem amplitudeBound_nonneg (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z : Coefficients) (i : Fin 90) : 0 ≤ amplitudeBound W z i :=
  mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

/-- A sharp per-monomial complex norm bound.  Pointwise Cauchy in the two
`W` coordinates avoids the extra factor `sqrt 2` of a Frobenius estimate. -/
theorem amplitudeMatrix_complex_norm_bound_index
    (W : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients)
    (p : P) (k : Fin 6) (x : ℂ) :
    length (amplitudeMatrix W z (phasorIndex p k) *ᵥ ![x.re, x.im]) ≤
      (‖z p k‖ * Real.sqrt (pairEnergy W p)) * ‖x‖ := by
  let q := z p k * x
  apply (sq_le_sq₀ (length_nonneg _)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _))).mp
  rw [square_length]
  calc
    energy (amplitudeMatrix W z (phasorIndex p k) *ᵥ ![x.re, x.im]) =
        ∑ j, (W j (realRow p) * q.re + W j (imagRow p) * q.im) ^ 2 := by
      simp only [energy]
      apply Finset.sum_congr rfl
      intro j _
      rw [amplitudeMatrix_mulVec_complex_index]
    _ ≤ ∑ j, ((W j (realRow p)) ^ 2 + (W j (imagRow p)) ^ 2) * ‖q‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith only [sq_nonneg (W j (realRow p) * q.im - W j (imagRow p) * q.re)]
    _ = pairEnergy W p * ‖q‖ ^ 2 := by
      simp only [pairEnergy, Finset.sum_mul]
    _ = (‖z p k‖ * Real.sqrt (pairEnergy W p) * ‖x‖) ^ 2 := by
      have hq : ‖q‖ = ‖z p k‖ * ‖x‖ := by simp [q]
      simp only [hq, mul_pow, Real.sq_sqrt (pairEnergy_nonneg W p)]
      ring

theorem amplitudeMatrix_complex_norm_bound (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z : Coefficients) (i : Fin 90) (x : ℂ) :
    length (amplitudeMatrix W z i *ᵥ ![x.re, x.im]) ≤ amplitudeBound W z i * ‖x‖ := by
  have hi : phasorIndex (phasorPair i).1 (phasorPair i).2 = i := by
    simp [phasorIndex, phasorPair]
  have bound := amplitudeMatrix_complex_norm_bound_index W z
    (phasorPair i).1 (phasorPair i).2 x
  rw [hi] at bound
  simpa only [amplitudeBound] using bound

theorem amplitudeMatrix_op (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z : Coefficients) (i : Fin 90) : Op (amplitudeMatrix W z i) (amplitudeBound W z i) := by
  intro v
  let x : ℂ := ⟨v 0, v 1⟩
  have hv : v = ![x.re, x.im] := by
    funext c
    fin_cases c <;> rfl
  rw [hv, length_complex_re_im]
  exact amplitudeMatrix_complex_norm_bound W z i x

/-- The completely explicit line obtained from `weighted_monomial_taylor_bound`
and the per-monomial complex norm bounds. -/
theorem packed_length_by_amplitudes (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z g : Coefficients) :
    length (W *ᵥ pack (rowSums z g)) ≤
      ∑ i, amplitudeBound W z i * ‖g (phasorPair i).1 (phasorPair i).2‖ := by
  apply packed_length_bound W z g (amplitudeBound W z)
    (fun i => ‖g (phasorPair i).1 (phasorPair i).2‖)
  · exact fun i => amplitudeMatrix_op W z i
  · exact fun i => amplitudeBound_nonneg W z i
  · exact fun _ => le_rfl

theorem term_factor (z u a b : ℂ) (n : Fin 6) (t : ℂ) :
    PredictorJets.term (z * u) a b n t = z * PredictorJets.term u a b n t := by
  simp only [PredictorJets.term]
  ring

theorem coordinate_factor (z u : Coefficients) (a b : Directions)
    (n : Fin 6) (t : ℝ) :
    coordinate (fun p k => z p k * u p k) a b n t =
      pack (rowSums z (fun p k =>
        PredictorJets.term (u p k) (a p k : ℂ) (b p k : ℂ) n (t : ℂ))) := by
  have row_factor (p : P) :
      PredictorJets.row (fun k => z p k * u p k) (a p) (b p) n t =
        ∑ k, z p k * PredictorJets.term (u p k) (a p k : ℂ) (b p k : ℂ) n (t : ℂ) := by
    unfold PredictorJets.row
    apply Finset.sum_congr rfl
    intro k _
    exact term_factor (z p k) (u p k) (a p k : ℂ) (b p k : ℂ) n (t : ℂ)
  funext i
  by_cases hi : isImag i = true <;>
    simp [coordinate, pack, hi, rowSums, row_factor]

theorem coordinate_decomposition (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z u : Coefficients) (a b : Directions) (n : Fin 6) (t : ℝ) :
    W *ᵥ coordinate (fun p k => z p k * u p k) a b n t =
      ∑ i, amplitudeMatrix W z i *ᵥ phasorVector (fun p k =>
        PredictorJets.term (u p k) (a p k : ℂ) (b p k : ℂ) n (t : ℂ)) i := by
  rw [coordinate_factor]
  exact packed_phasor_decomposition W z _

theorem projected_norm_eq_length (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z : Coefficients) (a b : Directions) (n : Fin 6) (t : ℝ) :
    ‖projected W z a b n t‖ = length (W *ᵥ coordinate z a b n t) := by
  change ‖projected W z a b n t‖ =
    Real.sqrt (∑ i, (projected W z a b n t i) ^ 2)
  rw [← EuclideanSpace.real_norm_sq_eq (projected W z a b n t),
    Real.sqrt_sq (norm_nonneg _)]

theorem projected_norm_bound (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z u : Coefficients) (a b : Directions) (n : Fin 6) (t : ℝ)
    (c d : Fin 90 → ℝ)
    (hA : ∀ i, Op (amplitudeMatrix W z i) (c i)) (hc : ∀ i, 0 ≤ c i)
    (hg : ∀ i, ‖PredictorJets.term (u (phasorPair i).1 (phasorPair i).2)
      ((a (phasorPair i).1 (phasorPair i).2 : ℝ) : ℂ)
      ((b (phasorPair i).1 (phasorPair i).2 : ℝ) : ℂ) n (t : ℂ)‖ ≤ d i) :
    ‖projected W (fun p k => z p k * u p k) a b n t‖ ≤ ∑ i, c i * d i := by
  rw [projected_norm_eq_length, coordinate_factor]
  exact packed_length_bound W z _ c d hA hc hg

theorem projected_norm_by_amplitudes (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z u : Coefficients) (a b : Directions) (n : Fin 6) (t : ℝ) :
    ‖projected W (fun p k => z p k * u p k) a b n t‖ ≤
      ∑ i, amplitudeBound W z i * ‖PredictorJets.term (u (phasorPair i).1 (phasorPair i).2)
        ((a (phasorPair i).1 (phasorPair i).2 : ℝ) : ℂ)
        ((b (phasorPair i).1 (phasorPair i).2 : ℝ) : ℂ) n (t : ℂ)‖ := by
  rw [projected_norm_eq_length, coordinate_factor]
  exact packed_length_by_amplitudes W z _

/-- The actual fifth predictor jet is the unit-phasor instance of the exact
decomposition; no jet formula is assumed. -/
theorem predictor_fifth_decomposition (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z : Coefficients) (a b : Directions) (t : ℝ) :
    W *ᵥ coordinate z a b 5 t =
      ∑ i, amplitudeMatrix W z i *ᵥ phasorVector (fun p k =>
        PredictorJets.term 1 (a p k : ℂ) (b p k : ℂ) 5 (t : ℂ)) i := by
  simpa only [mul_one] using
    (coordinate_decomposition W z (fun _ _ => (1 : ℂ)) a b 5 t)

theorem predictor_fifth_norm_by_amplitudes (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z : Coefficients) (a b : Directions) (t : ℝ) :
    ‖projected W z a b 5 t‖ ≤
      ∑ i, amplitudeBound W z i * ‖PredictorJets.term 1
        ((a (phasorPair i).1 (phasorPair i).2 : ℝ) : ℂ)
        ((b (phasorPair i).1 (phasorPair i).2 : ℝ) : ℂ) 5 (t : ℂ)‖ := by
  simpa only [mul_one] using
    (projected_norm_by_amplitudes W z (fun _ _ => (1 : ℂ)) a b 5 t)

noncomputable def normalCoefficients (z : Coefficients) (d : Directions) : Coefficients :=
  fun p k => z p k * (Complex.I * (d p k : ℂ))

theorem normalJet_factor (z : ℂ) (a b d : ℝ) (n : Fin 6) (t : ℝ) :
    PredictorJets.normalJet z a b d n t =
      z * PredictorJets.term (Complex.I * (d : ℂ)) (a : ℂ) (b : ℂ) n (t : ℂ) := by
  simpa only [PredictorJets.normalJet] using
    (term_factor z (Complex.I * (d : ℂ)) (a : ℂ) (b : ℂ) n (t : ℂ))

/-- At order three, the coordinates are exactly the row sums of the actual
`ScalarNormalPhaseJets.normalJet`. -/
theorem normal_third_coordinate (z : Coefficients) (a b d : Directions) (t : ℝ) :
    coordinate (normalCoefficients z d) a b 3 t =
      pack (fun p => ∑ k, PredictorJets.normalJet (z p k) (a p k) (b p k) (d p k) 3 t) := by
  change coordinate (fun p k => z p k * (Complex.I * (d p k : ℂ))) a b 3 t = _
  rw [coordinate_factor]
  apply congrArg pack
  funext p
  apply Finset.sum_congr rfl
  intro k _
  exact (normalJet_factor (z p k) (a p k) (b p k) (d p k) 3 t).symm

theorem normal_third_decomposition (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z : Coefficients) (a b d : Directions) (t : ℝ) :
    W *ᵥ coordinate (normalCoefficients z d) a b 3 t =
      ∑ i, amplitudeMatrix W z i *ᵥ phasorVector (fun p k =>
        PredictorJets.term (Complex.I * (d p k : ℂ)) (a p k : ℂ) (b p k : ℂ) 3 (t : ℂ)) i := by
  simpa only [normalCoefficients] using
    (coordinate_decomposition W z (fun p k => Complex.I * (d p k : ℂ)) a b 3 t)

theorem normal_third_norm_by_amplitudes (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z : Coefficients) (a b d : Directions) (t : ℝ) :
    ‖projected W (normalCoefficients z d) a b 3 t‖ ≤
      ∑ i, amplitudeBound W z i * ‖PredictorJets.term
        (Complex.I * ((d (phasorPair i).1 (phasorPair i).2 : ℝ) : ℂ))
        ((a (phasorPair i).1 (phasorPair i).2 : ℝ) : ℂ)
        ((b (phasorPair i).1 (phasorPair i).2 : ℝ) : ℂ) 3 (t : ℂ)‖ := by
  simpa only [normalCoefficients] using
    (projected_norm_by_amplitudes W z (fun p k => Complex.I * (d p k : ℂ)) a b 3 t)

#print axioms packed_phasor_decomposition
#print axioms packed_length_by_amplitudes
#print axioms predictor_fifth_norm_by_amplitudes
#print axioms normal_third_norm_by_amplitudes

run_cmd do
  for n in [``packed_phasor_decomposition, ``packed_length_by_amplitudes,
    ``predictor_fifth_norm_by_amplitudes, ``normal_third_norm_by_amplitudes] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.SharpAmplitudeLine
