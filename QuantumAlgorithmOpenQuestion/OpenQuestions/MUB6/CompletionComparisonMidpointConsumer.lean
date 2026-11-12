import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionPhaseCellZBound
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryRadianMembership
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionComparisonOperatorBound
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ColumnFrameKernelComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

/-!
# Generated-midpoint comparison source L consumer

Consumes the G53 real generated midpoint and the G55 real unitary membership
together with the G57 source max operator bounds.  The four finite indices come
from `completion_phase_cell_z_bound`; the midpoint `U` is the genuine
`unitaryRadianMatrix` of those indices; the three L/D/DPK constants are the G57
outputs at that `U`.  No `U` is self-chosen and the G57 three bounds are never
assumed.

Beyond the historical G58 v1 frozen card, the current v2 statement carries the G53 `GC` certificates
(`GC * (seedBlockC c)ᴴ = 1 - KC * KCᴴ` and `‖GC‖ ≤ 1 / mC`) and the G57 range
condition `(seedBlockC c)ᴴ * KC = 0` as explicit premises.  The G53 range
projection `GB * seedBlockB b = 1 - KB * KBᴴ` is derived from the card's GB
formula through `column_frame_kernel_complement_of_certificates`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QatlibDev.OpenQuestions.MUB6

/-- The actual generated-midpoint consumer for the comparison source L bound.
Premises beyond the historical v1 card, retained explicitly in v2, supply the G53 `GC` certificates and the G57
`C0†KC = 0` range condition; the G53 range projection follows from the GB
formula. -/
theorem completion_comparison_operator_bound_at_generated_midpoint
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ)
    (Rs mB mC : ℝ) (KB KC GB GC : Matrix (Fin 4) (Fin 2) ℂ) (N : ℕ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ i, Complex.normSq (c i) = 1)
    (hRs : 0 ≤ Rs) (hEnergy : (∑ k, s k ^ 2) ≤ Rs ^ 2)
    (hmB : 0 < mB) (hmC : 0 < mC) (hN : 0 < N) (hfour : 4 ∣ N)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hKB : KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hKC : KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hCRange : (seedBlockC c)ᴴ * KC = 0)
    (hProjection : GC * (seedBlockC c)ᴴ =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ)
    (hKernel : seedBlockB b * KB = 0)
    (hInverse : seedBlockB b * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hGBFormula : GB = (seedBlockB b)ᴴ * (seedBlockB b * (seedBlockB b)ᴴ)⁻¹)
    (hGB : ‖GB‖ ≤ 1 / mB) (hGC : ‖GC‖ ≤ 1 / mC) :
    let a' := a * Complex.exp (Complex.I * (s 0 : ℂ))
    let b' := fun j : Fin 4 => b j * Complex.exp
      (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))
    let c' := fun i : Fin 4 => c i * Complex.exp
      (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))
    completionBlockE H = seedBlockE a' →
    completionBlockB H = seedBlockB b' →
    completionBlockC H = seedBlockC c' →
    let Astar := min (2 : ℝ) (‖seedBlockE a‖ + Rs)
    let q := Rs ^ 2 * (1 + (Astar ^ 2 + 6) / mC ^ 2)
    q < 6 →
    ∃ ja : Fin (N / 2), ∃ jt : Fin (N / 4), ∃ jb jc : Fin N,
      let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (N : ℝ))
      let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (N : ℝ))
      let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (N : ℝ))
      let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (N : ℝ))
      let U := unitaryRadianMatrix alpha t beta gamma
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      let E0 := seedBlockE a
      let C0 := seedBlockC c
      let PK := KB * KBᴴ
      let Ds := -(C0 * E0ᴴ * GBᴴ)
      let Dk := (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
      let D := Ds + Dk
      let R : Matrix (Fin 4) (Fin 6) ℂ :=
        (Matrix.fromCols C0 D).submatrix id
          (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
      ‖R‖ ≤ max (Real.sqrt 6)
          (‖C0‖ * Real.sqrt (1 + (‖E0‖ / mB) ^ 2)) ∧
      ‖D‖ ≤ max (Real.sqrt 6) (‖C0‖ * ‖E0‖ / mB) ∧
      ‖D * PK‖ = Real.sqrt 6 := by
  -- G54 conditional bridge: the GB formula yields the G53 range projection.
  have hRange : GB * seedBlockB b =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ := by
    have hG : GB = (seedBlockB b)ᴴ *
        (((seedBlockB b)ᴴ)ᴴ * (seedBlockB b)ᴴ)⁻¹ := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hGBFormula
    have hMG : ((seedBlockB b)ᴴ)ᴴ * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rwa [Matrix.conjTranspose_conjTranspose]
    have hMK : ((seedBlockB b)ᴴ)ᴴ * KB = (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rwa [Matrix.conjTranspose_conjTranspose]
    have hcerts := column_frame_kernel_complement_of_certificates
      ((seedBlockB b)ᴴ) GB KB hG hMG hKB hMK
    simpa only [Matrix.conjTranspose_conjTranspose] using hcerts
  -- Unfold the phase lets and discharge the three phase matches.
  let a' := a * Complex.exp (Complex.I * (s 0 : ℂ))
  let b' := fun j : Fin 4 => b j * Complex.exp
    (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))
  let c' := fun i : Fin 4 => c i * Complex.exp
    (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))
  change completionBlockE H = seedBlockE a' →
    completionBlockB H = seedBlockB b' →
    completionBlockC H = seedBlockC c' → _
  intro hE hB hC
  let Astar := min (2 : ℝ) (‖seedBlockE a‖ + Rs)
  let q := Rs ^ 2 * (1 + (Astar ^ 2 + 6) / mC ^ 2)
  change q < 6 → _
  intro hq
  -- G53: the real generated four indices and midpoint U.
  have h53 := completion_phase_cell_z_bound H a b c s Rs mB mC KB KC GB GC N
    ha hb hc hRs hEnergy hmB hmC hN hfour hColumn hRow hKB hKC
    hKernel hInverse hRange hProjection hGB hGC
  have h53' := h53 hE hB hC hq
  -- Strip the G53 conclusion lets (p, h, Y) to expose the generated indices.
  let p := q / (Real.sqrt 6 + Real.sqrt (6 - q))
  let h := Real.pi / (N : ℝ)
  let Y := KCᴴ * completionBlockD H * KB
  change (∃ V : Matrix (Fin 2) (Fin 2) ℂ,
    V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - (Real.sqrt 6 : ℝ) • V) ≤ p ∧
    ∃ ja : Fin (N / 2), ∃ jt : Fin (N / 4), ∃ jb jc : Fin N, _) at h53'
  obtain ⟨_, _, _, ja, jt, jb, jc, _⟩ := h53'
  -- The genuine generated midpoint.
  let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (N : ℝ))
  let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (N : ℝ))
  let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (N : ℝ))
  let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (N : ℝ))
  let U := unitaryRadianMatrix alpha t beta gamma
  -- G55: real membership of the generated midpoint.
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    unitary_radian_matrix_mem_unitary alpha t beta gamma
  -- G57: the three source operator bounds at that U.
  have h57 := completion_comparison_operator_bounds
    (seedBlockE a) (seedBlockB b) (seedBlockC c) KB KC GB U mB
    hKB hKC hKernel hCRange hGBFormula hU hmB hGB
  -- Assemble the generated-midpoint consumer conclusion.
  refine ⟨ja, jt, jb, jc, ?_⟩
  change U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    (let E0 := seedBlockE a
     let C0 := seedBlockC c
     let PK := KB * KBᴴ
     let Ds := -(C0 * E0ᴴ * GBᴴ)
     let Dk := (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
     let D := Ds + Dk
     let R : Matrix (Fin 4) (Fin 6) ℂ :=
       (Matrix.fromCols C0 D).submatrix id
         (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
     ‖R‖ ≤ max (Real.sqrt 6)
         (‖C0‖ * Real.sqrt (1 + (‖E0‖ / mB) ^ 2)) ∧
     ‖D‖ ≤ max (Real.sqrt 6) (‖C0‖ * ‖E0‖ / mB) ∧
     ‖D * PK‖ = Real.sqrt 6)
  exact ⟨hU, h57⟩

end QatlibDev.OpenQuestions.MUB6
