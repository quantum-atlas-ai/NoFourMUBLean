/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# G0-R0-c · polylog 指数条件失败引理

对应论文前提：arXiv:2608.05321 Theorem A 前提 `N/p = polylog(N)` 与
Theorem B 前提 (iii) `Exp(A)/p = poly(log|G|)`。

对 A = Z_N 有 Exp(Z_N) = N（Mathlib `ZMod.exponent`，见 G0R0d.lean），p = 2 时比值为
N/2。本文件形式化 polylog 谓词并证明：对任意 p > 0、k、c > 0，`n/p ≤ c·(log n)^k`
不可能终归成立。依据 Mathlib
`Real.isLittleO_pow_log_id_atTop : (fun x => log x ^ k) =o[atTop] id`
（该引理现成，无需手推 tendsto；详见 FORMALIZE_LOG.md）。
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false

open Filter Asymptotics Real

/-- 研究稿 polylog 谓词：变量 `n`（在 D_N 情形代表 |A| = N，此时 Exp(A)/p = N/2）
满足 `n/p ≤ c·(log n)^k` 终归成立。 -/
def PolyLogBound (p : ℕ) (k : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ((n : ℝ) / p) ≤ c * (Real.log n) ^ k

/-- **G0-R0-c 主引理**：对任意 `p > 0`、`k ∈ ℕ`、`c > 0`，`PolyLogBound p k c` 失败。 -/
theorem not_polyLogBound (p k : ℕ) (c : ℝ) (hp : 0 < p) (hc : 0 < c) :
    ¬ PolyLogBound p k c := by
  intro hb
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hb
  have hle : ∀ c' : ℝ, 0 < c' → ∀ᶠ x in Filter.atTop, ‖Real.log x ^ k‖ ≤ c' * ‖(x : ℝ)‖ :=
    fun c' hc' => Asymptotics.isLittleO_iff.mp isLittleO_pow_log_id_atTop (c := c') hc'
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hle (1 / (4 * (p : ℝ) * c)) (by positivity))
  -- 取足够大的自然数 n，同时落入 hb 与 hl 的终归窗口
  set n : ℕ := max N1 4 + Nat.ceil (max N2 0 : ℝ) + 1 with hndef
  have hn1 : N1 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have h4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hnceil : Nat.ceil (max N2 0 : ℝ) + 1 ≤ n := by omega
  have hnge : N2 ≤ (n : ℝ) := by
    have h1 : N2 ≤ (max N2 0 : ℝ) := le_max_left N2 (0 : ℝ)
    have h2 : (max N2 0 : ℝ) ≤ ((Nat.ceil (max N2 0 : ℝ) : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (max N2 0 : ℝ) : ℕ) : ℝ)
        ≤ ((Nat.ceil (max N2 0 : ℝ) + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ _)
    have h4 : ((Nat.ceil (max N2 0 : ℝ) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnceil
    calc N2 ≤ (max N2 0 : ℝ) := h1
      _ ≤ ((Nat.ceil (max N2 0 : ℝ) : ℕ) : ℝ) := h2
      _ ≤ ((Nat.ceil (max N2 0 : ℝ) + 1 : ℕ) : ℝ) := h3
      _ ≤ (n : ℝ) := h4
  have hnpos : (0 : ℝ) ≤ (n : ℝ) := by linarith [hn4]
  have hlogpos : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith [h4r])
  have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have habsn : (n : ℝ) = ‖(n : ℝ)‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hnpos]
  -- 合并两个终归界：n/p ≤ c·(log n)^k ≤ n/4
  have hkey : ((n : ℝ) / p) ≤ ((n : ℝ) / (4 * p)) := by
    have h2 := hN2 _ hnge
    rw [← habsn] at h2
    calc ((n : ℝ) / p) ≤ c * (Real.log (n : ℝ)) ^ k := hN1 n hn1
      _ = c * ‖Real.log (n : ℝ) ^ k‖ := by
          congr 1
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlogpos k)]
      _ ≤ c * ((1 / (4 * (p : ℝ) * c)) * (n : ℝ)) := mul_le_mul_of_nonneg_left h2 (le_of_lt hc)
      _ = ((n : ℝ) / (4 * p)) := by
          field_simp [hpr, show (0 : ℝ) < c from hc]
  have hle : (n : ℝ) ≤ (n : ℝ) / 4 := by
    have h5 := mul_le_mul_of_nonneg_right hkey hpr.le
    field_simp at h5
    linarith [h4r]
  exact absurd hle (by linarith [h4r, hnpos])
