import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedHigherJets
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPublishedProjection
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.MixedTensor
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (Phase delta bilinear)
open StoredJacobian (P)
open HigherJets (project)
open PublishedProjection (rowLinear)
open ProjectedPredictor (Normal)

/-- Apply a phase frame to Euclidean coordinates without changing the original basis order. -/
noncomputable def along {n : ℕ} (u : Fin n → Phase) (x : EuclideanSpace ℝ (Fin n)) : Phase :=
  ∑ i, (x i) • u i

/-- Flatten a pair of input coordinates in the published product order. -/
def order (m n : ℕ) : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv

/-- All ordered products of two Euclidean coordinate vectors. -/
noncomputable def dyad {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (m*n)) :=
  WithLp.toLp 2 fun j => x ((order m n).symm j).1 * y ((order m n).symm j).2

theorem dyad_order {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin m) (j : Fin n) : dyad x y (order m n (i,j)) = x i * y j := by
  change x ((order m n).symm ((order m n) (i,j))).1 *
      y ((order m n).symm ((order m n) (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

/-- The Euclidean norm of the ordered products is the product of the original norms. -/
theorem dyad_norm {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ‖dyad x y‖ = ‖x‖ * ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq x,
    EuclideanSpace.real_norm_sq_eq y]
  rw [← (order m n).sum_comp (fun j => (dyad x y j)^2), Fintype.sum_prod_type]
  simp only [dyad_order, mul_pow, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

private theorem row_along {n : ℕ} (u : Fin n → Phase) (x : EuclideanSpace ℝ (Fin n))
    (p : P) (k : Fin 6) : delta (along u x) p k = ∑ j, x j * delta (u j) p k := by
  change rowLinear p k (∑ j, x j • u j) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

private theorem reorder {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℂ) :
    (∑ k, ∑ j, ∑ i, f i j k) = ∑ i, ∑ j, ∑ k, f i j k := by
  calc
    _ = ∑ j, ∑ k, ∑ i, f i j k := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem expand {m n : ℕ} (z : P → Fin 6 → ℂ) (u : Fin m → Phase) (v : Fin n → Phase)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    bilinear z (along u x) (along v y) =
      ∑ i, ∑ j, (x i * y j) • bilinear z (u i) (v j) := by
  funext p
  simp only [bilinear, row_along, Finset.sum_apply, Pi.smul_apply, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
  rw [reorder]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A projected physical Gram derivative acts by its ordered coefficient matrix on the product directions. -/
theorem action {m n : ℕ} (w : Matrix (Fin 21) (Fin 30) ℝ) (z : P → Fin 6 → ℂ)
    (u : Fin m → Phase) (v : Fin n → Phase)
    (a : Matrix (Fin 21) (Fin (m*n)) ℝ)
    (column : ∀ i j k, a k (order m n (i,j)) = project w (bilinear z (u i) (v j)) k)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    project w (bilinear z (along u x) (along v y)) = Matrix.toEuclideanLin a (dyad x y) := by
  rw [expand, map_sum]
  simp only [map_sum, map_smul]
  apply PiLp.ext
  intro k
  let eval : Normal →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 21 => ℝ) k
  change eval (∑ i, ∑ j, (x i * y j) • project w (bilinear z (u i) (v j))) =
    ∑ l, a k l * dyad x y l
  rw [← (order m n).sum_comp (fun l => a k l * dyad x y l), Fintype.sum_prod_type]
  simp only [map_sum, map_smul, smul_eq_mul, dyad_order, column]
  change (∑ i, ∑ j, (x i * y j) * project w (bilinear z (u i) (v j)) k) = _
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact mul_comm _ _

/-- A certified coefficient norm controls the same projected physical derivative on arbitrary directions. -/
theorem norm_le {m n : ℕ} (w : Matrix (Fin 21) (Fin 30) ℝ) (z : P → Fin 6 → ℂ)
    (u : Fin m → Phase) (v : Fin n → Phase)
    (a : Matrix (Fin 21) (Fin (m*n)) ℝ)
    (column : ∀ i j k, a k (order m n (i,j)) = project w (bilinear z (u i) (v j)) k)
    (c : ℝ) (certified : ∀ b, ‖Matrix.toEuclideanLin a b‖ ≤ c * ‖b‖)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ‖project w (bilinear z (along u x) (along v y))‖ ≤ c * ‖x‖ * ‖y‖ := by
  rw [action w z u v a column, mul_assoc, ← dyad_norm x y]
  exact certified _

#print axioms norm_le
run_cmd do
  for ax in ← Lean.collectAxioms ``norm_le do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.MixedTensor
