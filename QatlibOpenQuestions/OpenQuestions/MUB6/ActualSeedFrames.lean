module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedBlockData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedColumnFrameInverse
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedColumnFrameInverseNorm
public import QatlibOpenQuestions.OpenQuestions.MUB6.ColumnFrameKernelComplement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QatlibDev.OpenQuestions.MUB6

/-- Under one unit shared entry and a vanishing seed sum, the four-phase tail
has norm at most two. -/
theorem vanishing_seed_tail_sum_norm_le_two
    (a : ℂ) (p : Fin 4 → ℂ)
    (ha : Complex.normSq a = 1)
    (hsum : 1 + a + ∑ i : Fin 4, p i = 0) :
    ‖(∑ i : Fin 4, p i)‖ ≤ (2 : ℝ) := by
  have haN : ‖a‖ = 1 := by
    have hs : ‖a‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, ha]
    nlinarith [norm_nonneg a]
  have he : ∑ i : Fin 4, p i = -(1 + a) := by
    linear_combination hsum
  rw [he, norm_neg]
  calc
    ‖(1 : ℂ) + a‖ ≤ ‖(1 : ℂ)‖ + ‖a‖ := norm_add_le _ _
    _ = 2 := by rw [norm_one, haN]; norm_num

/-- The tall column frame with a fixed first column of ones. -/
private def colFrame (p : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 2) ℂ :=
  fun i j => if j = 0 then 1 else p i

/-- The actual Gram inverse of a tall column frame. -/
private noncomputable def colInv (p : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 2) ℂ :=
  colFrame p * ((colFrame p) ᴴ * colFrame p)⁻¹

/-- Unit phases stay unit under conjugation. -/
private theorem conj_unit_phase (p : Fin 4 → ℂ)
    (hp : ∀ i, Complex.normSq (p i) = 1) :
    ∀ i, Complex.normSq ((starRingEnd ℂ) (p i)) = 1 := by
  intro i
  have h := Complex.normSq_conj (p i)
  simpa using h.trans (hp i)

/-- The conjugated four-phase tail has the same norm as the original tail. -/
private theorem conj_tail_norm_eq (p : Fin 4 → ℂ) :
    ‖(∑ i : Fin 4, (starRingEnd ℂ) (p i))‖ = ‖(∑ i : Fin 4, p i)‖ := by
  have h : (starRingEnd ℂ) (∑ i : Fin 4, p i)
      = ∑ i : Fin 4, (starRingEnd ℂ) (p i) := map_sum _ _ _
  rw [← h, Complex.norm_conj]

/-- `seedBlockB` adjoint is exactly the column frame of the conjugated tail. -/
private theorem seedBlockB_adjoint_colFrame (b : Fin 4 → ℂ) :
    (seedBlockB b) ᴴ = colFrame (fun i => (starRingEnd ℂ) (b i)) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, seedBlockB, colFrame]
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj]

/-- `seedBlockC` is exactly the column frame of the tail `c`. -/
private theorem seedBlockC_eq_colFrame (c : Fin 4 → ℂ) :
    seedBlockC c = colFrame c := rfl

/-- One column-frame side: unit phases with tail norm at most two give the
inverse frame, an orthonormal kernel frame, both projector identities and the
uniform inverse-norm margin. -/
private theorem column_frame_side_certificates
    (p : Fin 4 → ℂ)
    (hp : ∀ i, Complex.normSq (p i) = 1)
    (hle : ‖(∑ i : Fin 4, p i)‖ ≤ (2 : ℝ)) :
    ∃ K : Matrix (Fin 4) (Fin 2) ℂ,
      K ᴴ * K = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (colFrame p) ᴴ * K = 0 ∧
      (colFrame p) ᴴ * colInv p = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      colInv p * (colFrame p) ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - K * K ᴴ ∧
      ‖colInv p‖ ≤ 1 / Real.sqrt 2 := by
  let S : ℂ := ∑ i : Fin 4, p i
  let M : Matrix (Fin 4) (Fin 2) ℂ := fun i j => if j = 0 then 1 else p i
  let d : ℝ := 16 - ‖S‖ ^ 2
  let Gform : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => if j = 0 then
      ((4 : ℂ) - p i * (starRingEnd ℂ) S) / (d : ℂ)
    else ((4 : ℂ) * p i - S) / (d : ℂ)
  have hgap : ‖(∑ i : Fin 4, p i)‖ < (4 : ℝ) :=
    hle.trans_lt (by norm_num)
  have hFacts := seed_column_frame_explicit_inverse p hp hgap
  change M ᴴ * M = !![4, S; (starRingEnd ℂ) S, 4] ∧
    0 < d ∧ (M ᴴ * M).det = (d : ℂ) ∧
    IsUnit (M ᴴ * M).det ∧
    Gform = M * (M ᴴ * M)⁻¹ ∧
    M ᴴ * Gform = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    Gform ᴴ * M = (1 : Matrix (Fin 2) (Fin 2) ℂ) at hFacts
  rcases hFacts with ⟨_, _, _, hUnit, hGform, hMG, _⟩
  have hG : Gform = colInv p := hGform
  have hUnit' : IsUnit ((colFrame p) ᴴ * colFrame p).det := hUnit
  have hMG' : (colFrame p) ᴴ * colInv p = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← hG]
    exact hMG
  rcases column_frame_kernel_complement_exists (colFrame p) hUnit' with
    ⟨K, hKK, hMK, hComp⟩
  have hGM : colInv p * (colFrame p) ᴴ
      = (1 : Matrix (Fin 4) (Fin 4) ℂ) - K * K ᴴ := hComp
  have hNorm : ‖colInv p‖ ≤ 1 / Real.sqrt 2 := by
    rw [← hG]
    have hN := seed_column_frame_inverse_operator_norm p hp hgap
    change ‖Gform‖ = 1 / Real.sqrt (4 - ‖S‖) at hN
    rw [hN]
    have h2le : (2 : ℝ) ≤ 4 - ‖S‖ := by
      have : 0 ≤ ‖S‖ := norm_nonneg S
      linarith
    have hDelta : (0 : ℝ) < 4 - ‖S‖ := by
      have : 0 ≤ ‖S‖ := norm_nonneg S
      linarith
    have hsqrt : Real.sqrt 2 ≤ Real.sqrt (4 - ‖S‖) :=
      Real.sqrt_le_sqrt h2le
    have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqD : (0 : ℝ) < Real.sqrt (4 - ‖S‖) := Real.sqrt_pos.mpr hDelta
    rw [one_div_le_one_div hsqD hsq2]
    exact hsqrt
  exact ⟨K, hKK, hMK, hMG', hGM, hNorm⟩

/-- Actual vanishing seed blocks carry the full package of column-frame,
kernel-frame, inverse and range projector certificates, with the uniform
inverse-norm margin `1 / √2`. The B-side column frame uses the conjugated
tail `conjb`, so the original vanishing sum for `b` is transported by
`map_sum` and `norm_conj`; the C-side column frame uses `c` directly. -/
theorem vanishing_seed_frame_certificates
    (a : ℂ) (b c : Fin 4 → ℂ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ i, Complex.normSq (b i) = 1)
    (hc : ∀ i, Complex.normSq (c i) = 1)
    (hbSum : 1 + a + ∑ i : Fin 4, b i = 0)
    (hcSum : 1 + a + ∑ i : Fin 4, c i = 0) :
    let B0 := seedBlockB b
    let C0 := seedBlockC c
    let GB := B0ᴴ * (B0 * B0ᴴ)⁻¹
    let GC := C0 * (C0ᴴ * C0)⁻¹
    ∃ KB KC : Matrix (Fin 4) (Fin 2) ℂ,
      KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      B0 * KB = 0 ∧ C0ᴴ * KC = 0 ∧
      B0 * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      C0ᴴ * GC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      GB * B0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ ∧
      GC * C0ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ ∧
      ‖GB‖ ≤ 1 / Real.sqrt 2 ∧ ‖GC‖ ≤ 1 / Real.sqrt 2 := by
  let B0 : Matrix (Fin 2) (Fin 4) ℂ := seedBlockB b
  let C0 : Matrix (Fin 4) (Fin 2) ℂ := seedBlockC c
  let GB : Matrix (Fin 4) (Fin 2) ℂ := B0 ᴴ * (B0 * B0 ᴴ)⁻¹
  let GC : Matrix (Fin 4) (Fin 2) ℂ := C0 * (C0 ᴴ * C0)⁻¹
  change ∃ KB KC : Matrix (Fin 4) (Fin 2) ℂ, _
  -- B-side column frame: conjugated tail `conjb`.
  let pb : Fin 4 → ℂ := fun i => (starRingEnd ℂ) (b i)
  have hpB : ∀ i, Complex.normSq (pb i) = 1 := conj_unit_phase b hb
  have hb2 : ‖(∑ i : Fin 4, b i)‖ ≤ (2 : ℝ) :=
    vanishing_seed_tail_sum_norm_le_two a b ha hbSum
  have hpbNorm : ‖(∑ i : Fin 4, pb i)‖ = ‖(∑ i : Fin 4, b i)‖ :=
    conj_tail_norm_eq b
  have hpb2 : ‖(∑ i : Fin 4, pb i)‖ ≤ (2 : ℝ) := by
    rw [hpbNorm]
    exact hb2
  have hc2 : ‖(∑ i : Fin 4, c i)‖ ≤ (2 : ℝ) :=
    vanishing_seed_tail_sum_norm_le_two a c ha hcSum
  -- Identifications of the seed blocks with the column-frame shape.
  have hB0 : (seedBlockB b) ᴴ = colFrame pb :=
    seedBlockB_adjoint_colFrame b
  have hB0adj : seedBlockB b = (colFrame pb) ᴴ := by
    rw [← hB0, Matrix.conjTranspose_conjTranspose]
  have hC0 : seedBlockC c = colFrame c :=
    seedBlockC_eq_colFrame c
  have hGB : B0 ᴴ * (B0 * B0 ᴴ)⁻¹ = colInv pb := by
    dsimp only [B0]
    rw [hB0, hB0adj]
    rfl
  have hGC : C0 * (C0 ᴴ * C0)⁻¹ = colInv c := by
    dsimp only [C0]
    rw [hC0]
    rfl
  have hSideB := column_frame_side_certificates pb hpB hpb2
  rcases hSideB with ⟨KB, hKBKB, hMBKB, hMBGB, hGBMB, hGBN⟩
  have hSideC := column_frame_side_certificates c hc hc2
  rcases hSideC with ⟨KC, hKCKC, hMCKC, hMCGC, hGCMC, hGCN⟩
  -- Assemble the ten outputs along the identifications.
  have hB0KB : B0 * KB = 0 := by
    dsimp only [B0]
    rw [hB0adj]
    exact hMBKB
  have hBGB : B0 * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp only [B0, GB]
    rw [hGB, hB0adj]
    exact hMBGB
  have hGBB0 : GB * B0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KB ᴴ := by
    dsimp only [B0, GB]
    rw [hGB, hB0adj]
    exact hGBMB
  have hGBN' : ‖GB‖ ≤ 1 / Real.sqrt 2 := by
    dsimp only [GB]
    rw [hGB]
    exact hGBN
  have hCtKC : C0 ᴴ * KC = 0 := by
    dsimp only [C0]
    rw [hC0]
    exact hMCKC
  have hCtGC : C0 ᴴ * GC = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp only [C0, GC]
    rw [hGC, hC0]
    exact hMCGC
  have hGCC0 : GC * C0 ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KC ᴴ := by
    dsimp only [C0, GC]
    rw [hGC, hC0]
    exact hGCMC
  have hGCN' : ‖GC‖ ≤ 1 / Real.sqrt 2 := by
    dsimp only [GC]
    rw [hGC]
    exact hGCN
  refine ⟨KB, KC, hKBKB, hKCKC, hB0KB, hCtKC, hBGB, hCtGC, hGBB0, hGCC0,
    hGBN', hGCN'⟩

end QatlibDev.OpenQuestions.MUB6
