import MUB6Joint.PilotBox.QuadraticFrameData
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasHessianTensorTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.QuadraticFrameNorm
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open QuadraticFrameData (scale defect)

/-- Cast an integer certificate at the common dyadic scale. -/
noncomputable def scaled {n : ℕ} (a : Matrix (Fin 21) (Fin n) ℤ) : Matrix (Fin 21) (Fin n) ℝ :=
  fun i j => (a i j : ℝ) / (scale : ℝ)

private theorem dot_scaled {n : ℕ} (a : Matrix (Fin 21) (Fin n) ℤ) (i j : Fin 21) :
    (scaled a * (scaled a)ᵀ) i j = ((∑ k, a i k*a j k : ℤ) : ℝ) / (scale : ℝ)^2 := by
  change (∑ k, ((a i k : ℝ)/scale)*((a j k : ℝ)/scale)) = _
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem transpose_energy {n : ℕ} (a : Matrix (Fin 21) (Fin n) ℝ) (y : Fin 21 → ℝ) :
    (∑ j, ((aᵀ *ᵥ y) j)^2) = y ⬝ᵥ ((a*aᵀ) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec a]
  simp [dotProduct, pow_two]

/-- A rational complement factor bounds the quadratic frame as a real Euclidean operator. -/
theorem certified_norm (z : Matrix (Fin 21) (Fin 16) ℤ) (f : Matrix (Fin 21) (Fin 21) ℤ)
    (center : ℤ) (cap : ℚ) (hc : 0 ≤ cap)
    (entry : ∀ i j, Int.natAbs (defect z f center i j) ≤ 2^52)
    (margin : ((center : ℚ) / (scale : ℚ))^2 + (21 : ℚ) / 2^28 ≤ cap^2)
    (x : Fin 16 → ℝ) :
    Real.sqrt (∑ k, (((scaled z) *ᵥ x) k)^2) ≤ (cap : ℝ) * Real.sqrt (∑ j, (x j)^2) := by
  let Z := scaled z
  let F := scaled f
  let s : ℝ := (center : ℝ) / (scale : ℝ)
  let D : Matrix (Fin 21) (Fin 21) ℝ := Z*Zᵀ + F*Fᵀ - s^2 • (1 : Matrix (Fin 21) (Fin 21) ℝ)
  have hd (i j : Fin 21) : |D i j| ≤ (1 : ℝ) / 2^28 := by
    have sc : (0 : ℝ) < (scale : ℝ)^2 := by norm_num [scale]
    have raw : D i j = (defect z f center i j : ℝ) / (scale : ℝ)^2 := by
      simp only [D,Z,F,s,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        Matrix.one_apply,dot_scaled,defect,Int.cast_sub,Int.cast_add,Int.cast_ite,Int.cast_pow,Int.cast_zero]
      by_cases e : i = j <;> simp [e] <;> ring
    rw [raw, abs_div, abs_of_pos sc]
    apply (div_le_iff₀ sc).mpr
    have from_int := Int.ofNat_le.mpr (entry i j)
    rw [Int.natCast_natAbs] at from_int
    have re : |(defect z f center i j : ℝ)| ≤ (2 : ℝ)^52 := by exact_mod_cast from_int
    exact re.trans (by norm_num [scale])
  have qm : s^2 + (1 / 2^28 : ℝ)*21 ≤ (cap : ℝ)^2 := by
    have e := (Rat.cast_le (K := ℝ)).mpr margin
    simp only [Rat.cast_pow,Rat.cast_add,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat,s] at e ⊢
    linarith only [e]
  have tr (y : Fin 21 → ℝ) : (∑ j, ((Zᵀ *ᵥ y) j)^2) ≤ (cap : ℝ)^2 * ∑ i, (y i)^2 := by
    let S := ∑ i, |y i|
    have row (i : Fin 21) : |(D *ᵥ y) i| ≤ (1 / 2^28 : ℝ)*S := by
      change |∑ j, D i j*y j| ≤ _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hd i j) (abs_nonneg _)
    have err : y ⬝ᵥ (D *ᵥ y) ≤ (1 / 2^28 : ℝ)*S^2 := by
      calc
        _ ≤ ∑ i, |y i*(D *ᵥ y) i| := Finset.sum_le_sum fun i _ => le_abs_self _
        _ ≤ ∑ i, |y i| * ((1 / 2^28 : ℝ)*S) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (row i) (abs_nonneg _)
        _ = S*((1 / 2^28 : ℝ)*S) := (Finset.sum_mul ..).symm
        _ = _ := by ring
    have mean : S^2 ≤ 21*∑ i, (y i)^2 := by
      simpa only [S,one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_ofNat,mul_one,sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 21 => (1:ℝ)) (fun i => |y i|)
    have eqn : y ⬝ᵥ (D *ᵥ y) = (∑ j, ((Zᵀ *ᵥ y) j)^2) +
        (∑ j, ((Fᵀ *ᵥ y) j)^2) - s^2 * ∑ i, (y i)^2 := by
      simp only [D, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, transpose_energy]
      congr 2
      simp [dotProduct,pow_two]
    have err' := err.trans (mul_le_mul_of_nonneg_left mean (by norm_num))
    rw [eqn] at err'
    have pos : 0 ≤ ∑ j, ((Fᵀ *ᵥ y) j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have sy : 0 ≤ ∑ i, (y i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have tail := mul_le_mul_of_nonneg_right qm sy
    nlinarith only [err',pos,tail]
  let y := Z *ᵥ x
  have e : (∑ i, (y i)^2) = (Zᵀ *ᵥ y) ⬝ᵥ x := by
    rw [dotProduct_comm (Zᵀ *ᵥ y),Matrix.dotProduct_transpose_mulVec]
    change (∑ i, (y i)^2) = ∑ i,y i*(Z *ᵥ x) i
    simp only [show Z *ᵥ x = y from rfl,pow_two]
  have cx := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Zᵀ *ᵥ y) x
  change ((Zᵀ *ᵥ y) ⬝ᵥ x)^2 ≤ _ at cx
  rw [← e] at cx
  have sy : 0 ≤ ∑ i, (y i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sx : 0 ≤ ∑ j, (x j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cap_pos : (0:ℝ) ≤ cap := by exact_mod_cast hc
  change Real.sqrt (∑ i, (y i)^2) ≤ (cap:ℝ)*Real.sqrt (∑ j, (x j)^2)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg cap_pos (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt sy,mul_pow,Real.sq_sqrt sx]
  rcases sy.eq_or_lt with zero | positive
  · rw [← zero]; positivity
  · have g := cx.trans (mul_le_mul_of_nonneg_right (tr y) sx)
    exact (le_of_mul_le_mul_left (a := ∑ i, (y i)^2) (by nlinarith only [g]) positive)


/-- The normal quadratic columns of the original predictor at seed 2346. -/
noncomputable def columns2346 : SourceChartCoordinates.QuadraticNormal :=
  HessianTensorTransport.coefficients (scaled QuadraticFrameData.z2346)

/-- Uniform physical phase Hessian bound in the original four real parameter coordinates. -/
theorem phase_quad2346 (p : PhysicalNormalMap.Parameters) :
    ‖MatchedPhaseError.flatten
      (MatchedPhaseError.quadratic (SourceChartCoordinates.quadraticColumn columns2346) p)‖ ≤
        (NormalBasis.frameBound : ℝ) * ((990943/65536) : ℝ) * ‖p‖^2 := by
  apply HessianTensorTransport.norm_of_spectral
  intro x
  have h := certified_norm QuadraticFrameData.z2346 QuadraticFrameData.factor2346
    16625264689152 (990943/65536) (by norm_num) QuadraticFrameData.smallDefect2346
    (by norm_num [scale]) x
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

#print axioms phase_quad2346

/-- The normal quadratic columns of the original predictor at seed 2569. -/
noncomputable def columns2569 : SourceChartCoordinates.QuadraticNormal :=
  HessianTensorTransport.coefficients (scaled QuadraticFrameData.z2569)

/-- Uniform physical phase Hessian bound in the original four real parameter coordinates. -/
theorem phase_quad2569 (p : PhysicalNormalMap.Parameters) :
    ‖MatchedPhaseError.flatten
      (MatchedPhaseError.quadratic (SourceChartCoordinates.quadraticColumn columns2569) p)‖ ≤
        (NormalBasis.frameBound : ℝ) * ((433731/32768) : ℝ) * ‖p‖^2 := by
  apply HessianTensorTransport.norm_of_spectral
  intro x
  have h := certified_norm QuadraticFrameData.z2569 QuadraticFrameData.factor2569
    14553597280256 (433731/32768) (by norm_num) QuadraticFrameData.smallDefect2569
    (by norm_num [scale]) x
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

#print axioms phase_quad2569

/-- The normal quadratic columns of the original predictor at seed 2598. -/
noncomputable def columns2598 : SourceChartCoordinates.QuadraticNormal :=
  HessianTensorTransport.coefficients (scaled QuadraticFrameData.z2598)

/-- Uniform physical phase Hessian bound in the original four real parameter coordinates. -/
theorem phase_quad2598 (p : PhysicalNormalMap.Parameters) :
    ‖MatchedPhaseError.flatten
      (MatchedPhaseError.quadratic (SourceChartCoordinates.quadraticColumn columns2598) p)‖ ≤
        (NormalBasis.frameBound : ℝ) * ((391261/32768) : ℝ) * ‖p‖^2 := by
  apply HessianTensorTransport.norm_of_spectral
  intro x
  have h := certified_norm QuadraticFrameData.z2598 QuadraticFrameData.factor2598
    13128540553216 (391261/32768) (by norm_num) QuadraticFrameData.smallDefect2598
    (by norm_num [scale]) x
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

#print axioms phase_quad2598

/-- The normal quadratic columns of the original predictor at seed 2634. -/
noncomputable def columns2634 : SourceChartCoordinates.QuadraticNormal :=
  HessianTensorTransport.coefficients (scaled QuadraticFrameData.z2634)

/-- Uniform physical phase Hessian bound in the original four real parameter coordinates. -/
theorem phase_quad2634 (p : PhysicalNormalMap.Parameters) :
    ‖MatchedPhaseError.flatten
      (MatchedPhaseError.quadratic (SourceChartCoordinates.quadraticColumn columns2634) p)‖ ≤
        (NormalBasis.frameBound : ℝ) * ((1028361/65536) : ℝ) * ‖p‖^2 := by
  apply HessianTensorTransport.norm_of_spectral
  intro x
  have h := certified_norm QuadraticFrameData.z2634 QuadraticFrameData.factor2634
    17253034557440 (1028361/65536) (by norm_num) QuadraticFrameData.smallDefect2634
    (by norm_num [scale]) x
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

#print axioms phase_quad2634

#print axioms certified_norm
run_cmd do
  for n in [``certified_norm, ``phase_quad2346, ``phase_quad2569, ``phase_quad2598, ``phase_quad2634] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.QuadraticFrameNorm
