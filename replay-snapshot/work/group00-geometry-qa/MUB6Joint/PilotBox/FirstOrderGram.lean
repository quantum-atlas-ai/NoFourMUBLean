import MUB6Joint.PilotBox.TangentDefect
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectNormalDerivative
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedHigherJets

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.FirstOrderGram
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (Phase delta)
open TangentArithmetic
open TangentIntervals (derivative)
open DirectDifference (centerProducts rowDerivative)
open StoredJacobian (P isImag rowIndex rows)
open ExactCenterGram (pack weighted component)
open HigherJets (project packLinear)
open PublishedProjection (rowLinear)

/-- The checked integer columns are read as real phase directions at their exact common scale. -/
noncomputable def phaseColumns {n : ℕ} (a : Grid n) (d : ℤ) (j : Fin n) : Phase :=
  fun i k => (a i k j : ℝ) / (d : ℝ)

/-- Apply the checked phase columns to a Euclidean coordinate vector. -/
noncomputable def horizontalDirection {n : ℕ} (a : Grid n) (d : ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : Phase :=
  ∑ j, (x j) • phaseColumns a d j

private theorem row_delta {n : ℕ} (a : Grid n) (d : ℤ) (x : EuclideanSpace ℝ (Fin n))
    (p : Fin 30) (k : Fin 6) :
    delta (horizontalDirection a d x) (rowIndex p) k =
      ∑ j, x j * ((rowDifference a p k j : ℝ) / (d : ℝ)) := by
  change rowLinear (rowIndex p) k (∑ j, (x j) • phaseColumns a d j) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  change x j * delta (phaseColumns a d j) (rowIndex p) k = _
  let indices := rows (rowIndex p)
  change x j * ((a indices.1 k j : ℝ) / (d : ℝ) - (a indices.2 k j : ℝ) / (d : ℝ)) =
    x j * (((a indices.1 k j - a indices.2 k j : ℤ) : ℝ) / (d : ℝ))
  rw [Int.cast_sub, sub_div]

/-- Packed physical first derivative at the center, in the precise real and imaginary order. -/
theorem packed_center (actual : Matrix (Fin 6) (Fin 6) ℂ) (d : Phase) (p : Fin 30) :
    pack (rowDerivative (centerProducts actual) 0 d) p =
      ∑ k, delta d (rowIndex p) k * weighted actual p k := by
  let f (k : Fin 6) (i : P) := Complex.I * centerProducts actual i k * (delta d i k : ℂ)
  have expand : rowDerivative (centerProducts actual) 0 d = ∑ k, f k := by
    funext i
    have z (k : Fin 6) : delta (0 : Phase) i k = 0 := by simp [delta]
    simp only [rowDerivative, z, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Finset.sum_apply, f]
  rw [expand]
  change (packLinear (∑ k, f k)) p = _
  rw [map_sum]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change pack (f k) p = _
  cases h : isImag p <;>
    simp [pack, weighted, component, h, f, centerProducts, Complex.mul_re, Complex.mul_im] <;> ring

/-- The real matrix checked by exact intervals is the physical projected first Gram derivative. -/
theorem action {n : ℕ} (actual : Matrix (Fin 6) (Fin 6) ℂ)
    (w : Matrix (Fin 21) (Fin 30) ℝ) (a : Grid n) (den : ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    project w (rowDerivative (centerProducts actual) 0 (horizontalDirection a den x)) =
      Matrix.toEuclideanLin w (Matrix.toEuclideanLin (Matrix.of (derivative actual a den)) x) := by
  have row (p : Fin 30) :
      pack (rowDerivative (centerProducts actual) 0 (horizontalDirection a den x)) p =
        Matrix.toEuclideanLin (Matrix.of (derivative actual a den)) x p := by
    rw [packed_center]
    change _ = ∑ j, derivative actual a den p j * x j
    simp only [row_delta, derivative, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  apply PiLp.ext
  intro i
  change ∑ p, w i p * pack (rowDerivative (centerProducts actual) 0 (horizontalDirection a den x)) p =
    ∑ p, w i p * Matrix.toEuclideanLin (Matrix.of (derivative actual a den)) x p
  simp only [row]

#print axioms action
run_cmd do
  for ax in ← Lean.collectAxioms ``action do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FirstOrderGram
