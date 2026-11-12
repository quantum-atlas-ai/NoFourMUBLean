import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ActualSeedFrames
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionPhaseCellZBound
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QatlibDev.OpenQuestions.MUB6

/-- Zero phase radius on a genuine vanishing seed joins the full G56
certificate package to a real zero-`Rs` generated cell with `N = 4`. The
`z` budget collapses to the pure cell-resolution term `√(0² + (6·π/4)²)`.
The B-side column frame continues to use the conjugated tail `conjb`, so
the original vanishing sum for `b` is transported by `map_sum`/`norm_conj`
exactly as in G56; no four-family existence is assumed. -/
theorem vanishing_seed_zero_radius_cell
    (H : Matrix (Fin 6) (Fin 6) ℂ) (a : ℂ) (b c : Fin 4 → ℂ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ i, Complex.normSq (b i) = 1)
    (hc : ∀ i, Complex.normSq (c i) = 1)
    (hbSum : 1 + a + ∑ i : Fin 4, b i = 0)
    (hcSum : 1 + a + ∑ i : Fin 4, c i = 0)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hE : completionBlockE H = seedBlockE a)
    (hB : completionBlockB H = seedBlockB b)
    (hC : completionBlockC H = seedBlockC c) :
    ∃ KB KC GB GC : Matrix (Fin 4) (Fin 2) ℂ,
      KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      seedBlockB b * KB = 0 ∧ (seedBlockC c)ᴴ * KC = 0 ∧
      seedBlockB b * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (seedBlockC c)ᴴ * GC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      GB * seedBlockB b = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ ∧
      GC * (seedBlockC c)ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ ∧
      ‖GB‖ ≤ 1 / Real.sqrt 2 ∧ ‖GC‖ ≤ 1 / Real.sqrt 2 ∧
      ∃ ja : Fin 2, ∃ jt : Fin 1, ∃ jb jc : Fin 4,
        let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 4)
        let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / 4)
        let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 4)
        let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 4)
        let U := unitaryRadianMatrix alpha t beta gamma
        let Dcomparison := -((seedBlockC c) * (seedBlockE a)ᴴ * GBᴴ) +
          (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
        Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
            (completionBlockD H - Dcomparison) ≤
          Real.sqrt ((0 : ℝ) ^ 2 + (6 * (Real.pi / 4)) ^ 2) := by
  -- G56: ten certificates from the vanishing sums (B-side via `conjb`).
  obtain ⟨KB, KC, hKB, hKC, hKernel, hCtKC, hBGB, hCtGC, hGBB0, hGCC0, hGBN,
    hGCN⟩ := vanishing_seed_frame_certificates a b c ha hb hc hbSum hcSum
  -- G56's real frames are the Gram inverses; keep them as G59 witnesses.
  set GB : Matrix (Fin 4) (Fin 2) ℂ := (seedBlockB b) ᴴ *
    ((seedBlockB b) * (seedBlockB b) ᴴ)⁻¹
  set GC : Matrix (Fin 4) (Fin 2) ℂ := (seedBlockC c) *
    ((seedBlockC c) ᴴ * seedBlockC c)⁻¹
  -- Phase matching under `s = 0` reduces to the given center matchings.
  have hE0 : completionBlockE H = seedBlockE
      (a * Complex.exp (Complex.I * (((fun _ : Fin 9 => (0:ℝ)) 0 : ℝ) : ℂ))) := by
    have hzero : (a : ℂ) * Complex.exp
        (Complex.I * (((fun _ : Fin 9 => (0:ℝ)) 0 : ℝ) : ℂ)) = a := by
      simp
    rw [hzero]
    exact hE
  have hB0 : completionBlockB H = seedBlockB
      (fun j : Fin 4 => b j * Complex.exp
        (Complex.I * (((fun _ : Fin 9 => (0:ℝ)) (Fin.castAdd 4 j).succ : ℝ) : ℂ))) := by
    have hzero : (fun j : Fin 4 => b j * Complex.exp
        (Complex.I * (((fun _ : Fin 9 => (0:ℝ)) (Fin.castAdd 4 j).succ : ℝ) : ℂ))) = b := by
      funext j
      simp
    rw [hzero]
    exact hB
  have hC0 : completionBlockC H = seedBlockC
      (fun i : Fin 4 => c i * Complex.exp
        (Complex.I * (((fun _ : Fin 9 => (0:ℝ)) (Fin.natAdd 4 i).succ : ℝ) : ℂ))) := by
    have hzero : (fun i : Fin 4 => c i * Complex.exp
        (Complex.I * (((fun _ : Fin 9 => (0:ℝ)) (Fin.natAdd 4 i).succ : ℝ) : ℂ))) = c := by
      funext i
      simp
    rw [hzero]
    exact hC
  -- G53 with zero radius and `N = 4` yields the real generated cell.
  have hz := completion_phase_cell_z_bound H a b c
    (fun _ : Fin 9 => (0:ℝ)) 0 (Real.sqrt 2) (Real.sqrt 2)
    KB KC GB GC 4 ha hb hc
    (by norm_num) (by simp)
    (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
    (by norm_num) (by norm_num)
    hColumn hRow hKB hKC hKernel hBGB hGBB0 hGCC0
    (show ‖GB‖ ≤ 1 / Real.sqrt 2 from hGBN)
    (show ‖GC‖ ≤ 1 / Real.sqrt 2 from hGCN)
    hE0 hB0 hC0 (by norm_num)
  -- Unpack: the polar comparator is irrelevant for G59; keep the real indices.
  obtain ⟨V, _, _, ja, jt, jb, jc, _, hzBound⟩ := hz
  refine ⟨KB, KC, GB, GC, hKB, hKC, hKernel, hCtKC, hBGB, hCtGC, hGBB0,
    hGCC0, hGBN, hGCN, ja, jt, jb, jc, ?_⟩
  -- Collapse the zero-radius `z` budget to the pure cell-resolution term.
  refine hzBound.trans (le_of_eq ?_)
  -- After `Rs = 0` the first square vanishes and `p = 0`, so only `6·h` survives.
  simp [zero_mul, zero_div, zero_pow two_ne_zero, add_zero, Nat.cast_ofNat]

end QatlibDev.OpenQuestions.MUB6
