module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrueQuadraticAction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-!
# The abstract quadratic correction identity and its Euclidean length bound
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericQuadratic
open NormalBasis (Cell frame frameBound frame_operator_bound)
open NormalGram (K N)
open NormalGram.Seed0 (length energy square_length length_add length_nonneg)

private theorem length_neg {n : Type*} [Fintype n] (y : n → ℝ) : length (-y) = length y := by
  simp [length,energy]

/-- Splitting the raw second derivative into its proposed part and its variation gives exactly the
signed correction `-frame *ᵥ (W *ᵥ s) - frame *ᵥ z`. -/
theorem generic_correction (J : Matrix K Cell ℝ) (W : Matrix N K ℝ) (z : N → ℝ)
    (s s₀ : K → ℝ) (wx : W * (J * frame) = 1) :
    -(frame *ᵥ (W *ᵥ s)) - frame *ᵥ z =
      -(frame *ᵥ (W *ᵥ ((J *ᵥ (frame *ᵥ z) + s₀) + (s - s₀)))) := by
  have wz : W *ᵥ (J *ᵥ (frame *ᵥ z)) = z := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc W J frame,wx,Matrix.one_mulVec]
  have q : (J *ᵥ (frame *ᵥ z) + s₀) + (s - s₀) = J *ᵥ (frame *ᵥ z) + s := by abel
  rw [q,Matrix.mulVec_add,wz,Matrix.mulVec_add]
  abel

/-- The Euclidean length of the correction is bounded by the frame operator bound applied to the
left-inverse norm times the residual and second-variation lengths. -/
theorem generic_correction_bound (J : Matrix K Cell ℝ) (W : Matrix N K ℝ) (z : N → ℝ)
    (s s₀ : K → ℝ) (wx : W * (J * frame) = 1) {R δ c : ℝ} (hc : 0 ≤ c)
    (op : ∀ x, length (W*ᵥ x) ≤ c*length x)
    (res : length (J *ᵥ (frame *ᵥ z) + s₀) ≤ R) (var : length (s - s₀) ≤ δ) :
    length (-(frame *ᵥ (W *ᵥ s)) - frame *ᵥ z) ≤
      (frameBound:ℝ) * (c * (R + δ)) := by
  have x0 : 0 ≤ (frameBound:ℝ) := by norm_num [frameBound]
  have r : length ((J *ᵥ (frame *ᵥ z) + s₀) + (s - s₀)) ≤ R + δ :=
    (length_add _ _).trans (add_le_add res var)
  rw [generic_correction J W z s s₀ wx,length_neg]
  exact (frame_operator_bound _).trans
    (mul_le_mul_of_nonneg_left ((op _).trans (mul_le_mul_of_nonneg_left r hc)) x0)



open FirstTangent (magnitude)
theorem matrix_directions {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) :
    length (A *ᵥ x) ≤ magnitude A * length x := by
  have hM : 0 ≤ magnitude A := Real.sqrt_nonneg _
  have a0 : 0 ≤ ∑ j, ∑ p, (A p j)^2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg hM (length_nonneg x))).mp
  rw [mul_pow,square_length,square_length]
  change (∑ p, (∑ j, A p j*x j)^2) ≤ _*∑ j, (x j)^2
  calc
    _ ≤ ∑ p, (∑ j, (A p j)^2) * (∑ l, (x l)^2) :=
      Finset.sum_le_sum (fun p _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A p) x)
    _ = (∑ j, ∑ p, (A p j)^2) * (∑ l, (x l)^2) := by
      rw [← Finset.sum_mul, Finset.sum_comm (f := fun p j => (A p j)^2)]
    _ = _ := by simp only [magnitude,Real.sq_sqrt a0]


open StoredJacobian (P)
open GramVariation (Phase bilinear)
open ExactCenterGram (pack pack_length)
open MatchedPhaseError (flatten)
open HessianWeights (flat_energy second_difference)
theorem packed_second_norm (z : P → Fin 6 → ℂ) (hz : ∀ p k, ‖z p k‖ ≤ 1001/1000) (A B : Phase) :
    length (pack (bilinear z A B)) ≤ (7/2:ℝ)*‖flatten A‖*‖flatten B‖ := by
  rw [pack_length]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _))).mp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),mul_pow,mul_pow,flat_energy,flat_energy]
  exact HessianWeights.second_bound hz A B

theorem quadratic_difference_norm (z : P → Fin 6 → ℂ) (hz : ∀ p k, ‖z p k‖ ≤ 1001/1000) (A B : Phase) :
    length (pack (bilinear z A A) - pack (bilinear z B B)) ≤
      (7/2:ℝ)*‖flatten (A-B)‖*(‖flatten A‖+‖flatten B‖) := by
  rw [second_difference]
  apply (length_add _ _).trans
  calc
    _ ≤ (7/2:ℝ)*‖flatten (A-B)‖*‖flatten A‖ + (7/2:ℝ)*‖flatten B‖*‖flatten (A-B)‖ :=
      add_le_add (packed_second_norm z hz (A-B) A) (packed_second_norm z hz B (A-B))
    _ = _ := by ring

theorem calibrated_quadratic_difference (z : P → Fin 6 → ℂ) (hz : ∀ p k, ‖z p k‖ ≤ 1001/1000) (A B : Phase)
    (r : ℝ) (hr : 0 ≤ r) (gap : ‖flatten (A-B)‖ ≤ (1/4000:ℝ)*r) (base : ‖flatten B‖ ≤ (2001/1000:ℝ)*r) :
    length (pack (bilinear z A A) - pack (bilinear z B B)) ≤
      (7/2:ℝ)*(1/4000)*(4002/1000+1/4000)*r^2 := by
  have tri : ‖flatten A‖ ≤ ‖flatten (A-B)‖+‖flatten B‖ := by
    simpa only [map_sub,sub_add_cancel] using norm_add_le (flatten (A-B)) (flatten B)
  have ab : ‖flatten A‖+‖flatten B‖ ≤ (4002/1000+1/4000:ℝ)*r := by linarith only [tri,gap,base]
  apply (quadratic_difference_norm z hz A B).trans
  calc
    _ ≤ ((7/2:ℝ)*((1/4000:ℝ)*r))*((4002/1000+1/4000:ℝ)*r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left gap (by norm_num)) ab
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hr))
    _ = _ := by ring


private theorem energy_dot {n : Type*} [Fintype n] (v : n → ℝ) : energy v=v ⬝ᵥ v := by
  simp [energy,dotProduct,pow_two]

private theorem trans_pair {m n : Type*} [Fintype n] [Fintype m] (a : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (a *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (aᵀ *ᵥ y) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem spectral_upper {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (a : Matrix m n ℝ) (limit : ℝ) (h0 : 0 ≤ limit)
    (pos : (limit^2 • (1 : Matrix n n ℝ)-aᵀ*a).PosSemidef) (x : n → ℝ) :
    length (a*ᵥx) ≤ limit*length x := by
  have h := pos.dotProduct_mulVec_nonneg x
  have eq : energy (a*ᵥx) = x ⬝ᵥ ((aᵀ*a)*ᵥx) := by
    rw [energy_dot,trans_pair,Matrix.mulVec_mulVec]
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul] at h
  change 0 ≤ limit^2*(x ⬝ᵥ x) - x ⬝ᵥ ((aᵀ*a)*ᵥx) at h
  rw [← eq,← energy_dot] at h
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg h0 (length_nonneg _))).mp
  rw [mul_pow,square_length,square_length]
  linarith only [h]

#print axioms generic_correction_bound
run_cmd do
  for decl in [``generic_correction_bound,``matrix_directions,``calibrated_quadratic_difference,``spectral_upper] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericQuadratic
