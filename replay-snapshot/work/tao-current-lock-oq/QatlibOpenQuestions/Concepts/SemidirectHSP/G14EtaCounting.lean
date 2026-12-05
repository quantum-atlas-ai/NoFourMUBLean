/-
G14EtaCounting.lean —— R17 / O3b 的 Lean 侧：η 计数的代数核（零 sorry）

对应 `routes/R17-joint-pgm-implementation.md`：
  * §1.2 质量守恒 `Σ_w η_w = |Ω|`：`sum_fiber_card`、`fiber_pos_iff`
  * §2.1 引理 R17-3（周期坍缩）的算术核：`eta_period_two`、`eta_period_two_card`
  * §3.1 推论 R17-8′（C–S 上界 ⟹ P ≤ 1）：`cs_sqrt`、`pgm_le_one`
  * §3.2 定理 R17-9（类对角 ⟹ ≤ 1/Q）：`class_diagonal_le`、`class_diagonal_le_inv`
  * §3.3 盲（常数归一）种子也给不出增益：`blind_le_inv`
  * §3.3 记账：`gain_eq`

未形式化（诚实）：`η` 的算术实例化（`M^(b,i) = Σ_{j<b} ν^j mod q_i`，需要对计数/特征标正交性的完整装置，
同 G13 的记录）；以及任何关于 subset-sum 计数**复杂度**的陈述（复杂度不是 Lean 的对象）。
-/
module

public import Mathlib.Tactic

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

namespace G14EtaCounting

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

/-! ## 0. 质量守恒：`Σ_w η_w = |Ω|` -/

variable {α ι : Type*} [Fintype α] [_decidableIndex : DecidableEq ι]

/-- 纤维基数之和 = 总点数（对 `f` 的像集求和）。 -/
theorem sum_fiber_card (f : α → ι) :
    (∑ y ∈ Finset.univ.image f, (Finset.univ.filter (fun x => f x = y)).card)
      = Fintype.card α := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α))
    (t := (Finset.univ.image f : Finset ι)) (f := f) (by
      intro x _
      exact Finset.mem_image_of_mem f (Finset.mem_univ x))
  simpa using h.symm

/-- `η_w > 0` ⟺ `w` 在像里。 -/
theorem fiber_pos_iff (f : α → ι) (w : ι) :
    0 < (Finset.univ.filter (fun x => f x = w)).card ↔ w ∈ Finset.univ.image f := by
  classical
  rw [Finset.card_pos, Finset.mem_image]
  constructor
  · rintro ⟨x, hx⟩
    rw [Finset.mem_filter] at hx
    exact ⟨x, Finset.mem_univ x, hx.2⟩
  · rintro ⟨x, -, rfl⟩
    exact ⟨x, by simp⟩

/-! ## 1. 周期坍缩（引理 R17-3 的算术核）

`G` 以 2 为周期时，`[0, 2t)` 上的和 = `t·(G 0 + G 1)`。取 `G i = 1[f i = w]` 即
`η_w^{(2t)} = t·η_w^{(2)}`（`eta_period_two_card`）。 -/

theorem eta_period_two (t : ℕ) (G : ℕ → ℕ) :
    (∑ i ∈ Finset.range (2 * t), G (i % 2)) = t * (G 0 + G 1) := by
  induction t with
  | zero => simp
  | succ n ih =>
      have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h0 : (2 * n) % 2 = 0 := by omega
      have h1 : (2 * n + 1) % 2 = 1 := by omega
      rw [h0, h1]
      ring

/-- `card` 版本：周期 2 的指示计数 = `t ×` 一个周期上的计数。 -/
theorem eta_period_two_card (t : ℕ) (p : ℕ → Bool) :
    ((Finset.range (2 * t)).filter (fun i => p (i % 2) = true)).card
      = t * ((Finset.range 2).filter (fun i => p i = true)).card := by
  have key := eta_period_two t (fun i => if p i = true then 1 else 0)
  simp only [Finset.card_filter]
  rw [show (∑ i ∈ Finset.range 2, (if p i = true then 1 else 0))
        = (if p 0 = true then 1 else 0) + (if p 1 = true then 1 else 0) by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        ring]
  exact key

/-! ## 2. C–S 上界（推论 R17-8′）：`(Σ√η)² ≤ k·Ση`，`k ≤ Q` ⟹ `P ≤ 1` -/

theorem cs_sqrt (s : Finset ι) (η : ι → ℝ) (hη : ∀ c ∈ s, 0 ≤ η c) :
    (∑ c ∈ s, Real.sqrt (η c)) ^ 2 ≤ (s.card : ℝ) * ∑ c ∈ s, η c := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun c => Real.sqrt (η c))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h2 : (∑ c ∈ s, Real.sqrt (η c) ^ 2) = ∑ c ∈ s, η c :=
    Finset.sum_congr rfl (fun c hc => by rw [Real.sq_sqrt (hη c hc)])
  rwa [h2] at h

/-- 块内成功率 `P = S²/(Q·M)`，`S² ≤ k·M`，`k ≤ Q` ⟹ `P ≤ 1`（`k = #classes`）。 -/
theorem pgm_le_one (S M Q k : ℝ) (hS : S ^ 2 ≤ k * M) (hk : k ≤ Q)
    (hQ : 0 < Q) (hM : 0 < M) :
    S ^ 2 / (Q * M) ≤ 1 := by
  rw [div_le_one (mul_pos hQ hM)]
  nlinarith [hS, hM]

/-- 增益恒等式：`P = (1/Q)·(S²/M)`（§3.3：盲值 `1/Q`，增益 `S²/M`）。 -/
theorem gain_eq (S M Q : ℝ) (hQ : Q ≠ 0) (hM : M ≠ 0) :
    S ^ 2 / (Q * M) = (1 / Q) * (S ^ 2 / M) := by
  field_simp

/-! ## 3. 定理 R17-9：类对角（无跨类）的 POVM ≤ 1/Q -/

/-- `f_c ≤ 1/(Q η_c)` ⟹ `Σ_c f_c η_c² ≤ (Σ_c η_c)/Q`（逐项 `f_c η_c² ≤ η_c/Q`）。 -/
theorem class_diagonal_le (s : Finset ι) (η f : ι → ℝ) (Q : ℝ)
    (hQ : 0 < Q) (hη : ∀ c ∈ s, 0 < η c)
    (hf : ∀ c ∈ s, f c ≤ 1 / (Q * η c)) :
    ∑ c ∈ s, f c * (η c) ^ 2 ≤ (∑ c ∈ s, η c) / Q := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun c hc => ?_
  have h1 : 0 < η c := hη c hc
  have h2 : f c * (η c) ^ 2 ≤ (1 / (Q * η c)) * (η c) ^ 2 :=
    mul_le_mul_of_nonneg_right (hf c hc) (by positivity)
  have h3 : (1 / (Q * η c)) * (η c) ^ 2 = η c / Q := by
    field_simp
  linarith [h2, h3.le, h3.ge]

/-- 除以总点数（`Ση = M`）：`P ≤ 1/Q`。 -/
theorem class_diagonal_le_inv (s : Finset ι) (η f : ι → ℝ) (Q M : ℝ)
    (hQ : 0 < Q) (hM : 0 < M) (hη : ∀ c ∈ s, 0 < η c)
    (hsum : (∑ c ∈ s, η c) = M)
    (hf : ∀ c ∈ s, f c ≤ 1 / (Q * η c)) :
    (∑ c ∈ s, f c * (η c) ^ 2) / M ≤ 1 / Q := by
  have h := class_diagonal_le s η f Q hQ hη hf
  rw [hsum] at h
  have hmul : (∑ c ∈ s, f c * (η c) ^ 2) * Q ≤ M := by
    have h1 : (∑ c ∈ s, f c * (η c) ^ 2) * Q ≤ (M / Q) * Q :=
      mul_le_mul_of_nonneg_right h (le_of_lt hQ)
    have h2 : (M / Q) * Q = M := by field_simp
    linarith [h1, h2.le, h2.ge]
  rw [div_le_div_iff₀ hM hQ]
  simpa using hmul

/-- 盲（常数归一，不含逐类 `η`）种子在最大纤维界 `η_c ≤ M` 下也给不出增益：
`f_c = 1/(Q M)` 时 `P = Ση²/(Q M²) ≤ 1/Q`。 -/
theorem blind_le_inv (s : Finset ι) (η : ι → ℝ) (Q M : ℝ)
    (hQ : 0 < Q) (hM : 0 < M) (hη : ∀ c ∈ s, 0 ≤ η c)
    (hsum : (∑ c ∈ s, η c) = M) :
    (∑ c ∈ s, (1 / (Q * M)) * (η c) ^ 2) / M ≤ 1 / Q := by
  have hle : ∀ c ∈ s, η c ≤ M := by
    intro c hc
    rw [← hsum]
    exact Finset.single_le_sum (f := η) (fun i hi => hη i hi) hc
  have hpos : 0 < 1 / (Q * M) := by positivity
  have hbase : ∑ c ∈ s, (1 / (Q * M)) * (η c) ^ 2 ≤ (∑ c ∈ s, η c) / Q := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun c hc => ?_
    have h0 : 0 ≤ η c := hη c hc
    have h1 : η c ≤ M := hle c hc
    have h2 : (1 / (Q * M)) * (η c) ^ 2 ≤ (1 / (Q * M)) * (η c * M) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpos)
      nlinarith [h0, h1]
    have h3 : (1 / (Q * M)) * (η c * M) = η c / Q := by
      field_simp
    linarith [h2, h3.le, h3.ge]
  rw [hsum] at hbase
  have hmul : (∑ c ∈ s, (1 / (Q * M)) * (η c) ^ 2) * Q ≤ M := by
    have h1 := mul_le_mul_of_nonneg_right hbase (le_of_lt hQ)
    have h2 : (M / Q) * Q = M := by field_simp
    linarith [h1, h2.le, h2.ge]
  rw [div_le_div_iff₀ hM hQ]
  simpa using hmul

end G14EtaCounting
