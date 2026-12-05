/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# G11 · 相干反算 D6 的算术/代数内核（零 sorry）

对应 `routes/R15-coherent-uncompute.md`。**本文件只做不需要量子电路语义的部分**：

1. **模逆正确性**（R15 §2）：`y1 + y2·r ≡ 0`、`y2` 可逆 ⟹ `r̂ = (−y1)·y2⁻¹ = r`。
   即"写回把 R 清零"这一事件的代数内容。用 `ZMod κ` 的 `Units`（不假设 κ 素）。
2. **Bennett 记账**（R15 §3）：compute-copy-uncompute 的门数 `2C + n`；后处理的 `14n²+2n ≤ 16n²`。
3. **相干 vs 测量的峰概率**（R15 §4，**本文件的核心**）：
   - 好集（`r̂ y = u`）**互斥**（`r̂` 是函数）——这是"分支不可干涉"的组合根源；
   - 峰概率的**上界** `P ≤ (Σ_u √s_u)²/(pQ)`（`peak_le`），其中 `s_u` 是分支 `u` 的"好集质量"；
   - **等号成立 ⟺ 每个 `s_u = 1`**（`eq_all_one`）——即后处理必须**确定性**成功；
   - 两个端点：确定性（相干）给出 `p/Q`，混合给出 `1/Q`，比值恰为 `p`。

**明确不做**（见 R15 §6）：酉算子/寄存器/测量的语义（Mathlib 空白）、
"可逆电路 ⟹ 经典可模拟"这一复杂性论断（纸面）、Shor 的 `4/π²`、连续分数的枚举性。
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace G11

/-! ## 1. 模逆：写回清零的代数内核

R13 §2.2 的 D6 想做的事：给定 $(y_1,y_2)$ 与关系 $y_1+y_2r\equiv0\ (\mathrm{mod}\ \kappa)$，
把 $r$ 写回，即 $R\mapsto R-r$。若 $y_2$ 是 unit，解唯一：$r=(-y_1)y_2^{-1}$。
本节证明"算出来的 $r̂$ 确实等于 $r$"，即 $R$ 被清零。
-/

/-- **模逆的基本恒等式**（`κ` 任意，含合数）：`y * y⁻¹ = 1`。 -/
theorem inv_mul_eq (κ : ℕ) [_nonzero : NeZero κ] (y : (ZMod κ)ˣ) :
    (y : ZMod κ) * ((y⁻¹ : (ZMod κ)ˣ) : ZMod κ) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- **写回清零**（R15 命题 R15-1 的代数部分）。
若 `y₁ + y₂·r = 0` 且 `y₂ = ↑u` 是 unit，则 `(−y₁)·u⁻¹ = r`：
把 `r̂ := (−y₁)·u⁻¹` XOR 进 `R` 后，`R` 上该分支确实变成 `0`。 -/
theorem writeback_eq (κ : ℕ) [_nonzero : NeZero κ] (y1 y2 r : ZMod κ) (u : (ZMod κ)ˣ)
    (hu : (u : ZMod κ) = y2) (h : y1 + y2 * r = 0) :
    (-y1) * ((u⁻¹ : (ZMod κ)ˣ) : ZMod κ) = r := by
  have h2 : y2 * r = -y1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
  calc (-y1) * ((u⁻¹ : (ZMod κ)ˣ) : ZMod κ)
      = (y2 * r) * ((u⁻¹ : (ZMod κ)ˣ) : ZMod κ) := by rw [h2]
    _ = r * (y2 * ((u⁻¹ : (ZMod κ)ˣ) : ZMod κ)) := by ring
    _ = r * 1 := by rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    _ = r := by ring

/-! ## 2. 好集互斥（分支不可干涉的组合根源）

`r̂ : Y → Z_κ` 是**函数**，故不同分支的"好集" `{y | r̂ y = u}` 两两不交。
这正是 §4 里 `⟨χ_u|χ_{u'}⟩ = 0`（测量版）的根源：`y` 一被读出，分支就被 `y` 的支撑集分开。
-/

/-- 好集互斥。 -/
theorem good_disjoint {Y : Type*} (rhat : Y → ℕ) {u v : ℕ} (h : u ≠ v) :
    Disjoint {y : Y | rhat y = u} {y : Y | rhat y = v} := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  exact h (hy1.symm.trans hy2)

/-- 好集互斥的"和"形式：对任意 `y`，`Σ_u 1_{r̂ y = u} ≤ 1`。 -/
theorem indicator_sum_le_one {Y : Type*} (rhat : Y → ℕ) (p : ℕ) (y : Y) :
    (∑ u ∈ Finset.range p, if rhat y = u then 1 else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have hsub : {u ∈ Finset.range p | rhat y = u} ⊆ {rhat y} := by
    intro u hu
    simp only [Finset.mem_filter] at hu
    simpa using hu.2.symm
  calc {u ∈ Finset.range p | rhat y = u}.card ≤ ({rhat y} : Finset ℕ).card :=
        Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton _

/-! ## 3. 门数记账

**Bennett**（compute → copy → uncompute）：门数 `2C + n`（`C` 为一次正向计算，`n` 为复制宽度）。
下界形式：`2C + n ≤ 3C`（`n ≤ C` 时，即复制不比计算贵）。

**后处理**（路线 I：模逆 + 模乘，全部可逆）的粗上界：
`C_red ≤ 2Ln`（L 比特 mod κ）、`C_gcd ≤ 4n²`、`C_inv ≤ 6n²`、`C_mul ≤ 2n²`、flag `≤ 2n`，
合计 `14n² + 2n`（取 L ≤ 2n）；Bennett 加倍后 `28n² + 2n ≤ 30n²`。
-/

/-- Bennett 记账。 -/
theorem bennett_gates (C n : ℕ) (hn : n ≤ C) : 2 * C + n ≤ 3 * C := by omega

/-- 后处理门数（未加倍）：`14n² + 2n ≤ 16n²`（`n ≥ 1`）。 -/
theorem post_gate_bound (n : ℕ) (hn : 1 ≤ n) : 14 * n ^ 2 + 2 * n ≤ 16 * n ^ 2 := by
  nlinarith

/-- Bennett 加倍后：`2(14n²+2n)+n ≤ 30n²`（`n ≥ 3`；`n=1,2` 时只差常数项，见 R15 §3.3）。 -/
theorem post_gate_bound_bennett (n : ℕ) (hn : 3 ≤ n) :
    2 * (14 * n ^ 2 + 2 * n) + n ≤ 30 * n ^ 2 := by
  have h : 5 * n ≤ 2 * n ^ 2 := by nlinarith
  nlinarith

/-- 与主块比较：后处理 `≤ 16n²` 而 `C_DLP ≈ 4n³`。
`n ≥ 4`（即 `q ≥ 16`）时增量 `≤ C_DLP`；`n ≤ 3` 时后处理与主块同量级（常数因子 4 倍内），
这正是 R15 §3.3 的诚实记账（小 `n` 上后处理**不可忽略**）。 -/
theorem post_vs_dlp (n : ℕ) (hn : 4 ≤ n) : 16 * n ^ 2 ≤ 4 * n ^ 3 := by
  have h : 0 < n := by omega
  nlinarith [sq_nonneg (n : ℤ)]

/-! ## 4. 峰概率：上界与等号条件（核心）

设分支数 `p`、`s_u ∈ [0,1]` 为分支 `u` 的"好集质量"（`Σ_u s_u ≤ 1`）。
**上界**（R15 命题 R15-2）：`P(peak) ≤ (Σ_u √s_u)² / (pQ) ≤ p/Q`。
**等号**（`P = p/Q`）⟺ 每个 `s_u = 1`（`eq_all_one`）——即后处理确定性成功。
-/

/-- `Σ_u √s_u ≤ p`（每项 `≤ 1`）。 -/
theorem sqrt_sum_le_card {p : ℕ} (s : Fin p → ℝ) (h0 : ∀ u, 0 ≤ s u)
    (h1 : ∀ u, s u ≤ 1) : ∑ u, Real.sqrt (s u) ≤ (p : ℝ) := by
  calc ∑ u, Real.sqrt (s u) ≤ ∑ _u : Fin p, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro u _
        apply (sq_le_sq₀ (Real.sqrt_nonneg (s u)) zero_le_one).mp
        simpa only [Real.sq_sqrt (h0 u), one_pow] using h1 u
    _ = (p : ℝ) := by simp

/-- **峰概率上界**（R15 命题 R15-2）：`(Σ√s)²/(pQ) ≤ p/Q`。 -/
theorem peak_le {p Q : ℕ} (hp : 0 < p) (hQ : 0 < Q) (s : Fin p → ℝ)
    (h0 : ∀ u, 0 ≤ s u) (h1 : ∀ u, s u ≤ 1) :
    (∑ u, Real.sqrt (s u)) ^ 2 / ((p : ℝ) * (Q : ℝ)) ≤ (p : ℝ) / (Q : ℝ) := by
  have hsum : ∑ u, Real.sqrt (s u) ≤ (p : ℝ) := sqrt_sum_le_card s h0 h1
  have hnn : (0 : ℝ) ≤ ∑ u, Real.sqrt (s u) :=
    Finset.sum_nonneg (fun u _ => Real.sqrt_nonneg (s u))
  have hq : (0 : ℝ) < (p : ℝ) * (Q : ℝ) := by
    have h1' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have h2' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    exact mul_pos h1' h2'
  have hsq : (∑ u, Real.sqrt (s u)) ^ 2 ≤ ((p : ℝ)) ^ 2 := by nlinarith
  calc (∑ u, Real.sqrt (s u)) ^ 2 / ((p : ℝ) * (Q : ℝ))
      ≤ ((p : ℝ) ^ 2) / ((p : ℝ) * (Q : ℝ)) := by
        exact div_le_div_of_nonneg_right hsq (le_of_lt hq)
    _ = (p : ℝ) / (Q : ℝ) := by
        have hp' : (p : ℝ) ≠ 0 := by positivity
        field_simp

/-- **等号条件**（R15 命题 R15-3）：若 `Σ_u √s_u = p` 且每项 `≤ 1`，则每个 `s_u = 1`。
即：恰好达到 `p/Q` 的**唯一**方式是"每个分支的好集质量为 1"（确定性后处理）。 -/
theorem eq_all_one {p : ℕ} (s : Fin p → ℝ) (h0 : ∀ u, 0 ≤ s u) (h1 : ∀ u, s u ≤ 1)
    (h : ∑ u, Real.sqrt (s u) = (p : ℝ)) : ∀ u, s u = 1 := by
  have hzero : ∑ u, (1 - Real.sqrt (s u)) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp [h]
  have hnn : ∀ u ∈ (Finset.univ : Finset (Fin p)), 0 ≤ 1 - Real.sqrt (s u) := by
    intro u _
    have hle : Real.sqrt (s u) ≤ 1 := by
      calc Real.sqrt (s u) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (h1 u)
        _ = 1 := Real.sqrt_one
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
  intro u
  have hu : Real.sqrt (s u) = 1 := by
    have := hall u (Finset.mem_univ u)
    linarith
  calc s u = (Real.sqrt (s u)) ^ 2 := (Real.sq_sqrt (h0 u)).symm
    _ = 1 := by rw [hu]; norm_num

/-- 逆命题（构造方向）：若每个 `s_u = 1`，则 `Σ_u √s_u = p`，等式成立。 -/
theorem all_one_imp_eq {p : ℕ} (s : Fin p → ℝ) (h : ∀ u, s u = 1) :
    ∑ u, Real.sqrt (s u) = (p : ℝ) := by
  simp [h]

/-! ### 4.1 两个端点与 `p` 倍关系

(a) **相干/确定性**：`p` 个分支振幅全对齐时 `P = p²/(pQ) = p/Q`；
(b) **混合**：`p` 个分支不可干涉时 `P = p/(pQ) = 1/Q`；
(c) 比值 `(p/Q)/(1/Q) = p` —— 这正是 R9 T2(a) 与 T2(c) 的 `0.25 / 0.125 = 2 = p`。
-/

theorem peak_coherent_eq {p Q : ℕ} (hp : 0 < p) (hQ : 0 < Q) :
    ((p : ℝ) ^ 2) / ((p : ℝ) * (Q : ℝ)) = (p : ℝ) / (Q : ℝ) := by
  have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  field_simp

theorem peak_incoherent_eq {p Q : ℕ} (hp : 0 < p) (hQ : 0 < Q) :
    (p : ℝ) / ((p : ℝ) * (Q : ℝ)) = 1 / (Q : ℝ) := by
  have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  field_simp

theorem gain_ratio {p Q : ℕ} (hp : 0 < p) (hQ : 0 < Q) :
    ((p : ℝ) / (Q : ℝ)) / (1 / (Q : ℝ)) = (p : ℝ) := by
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  field_simp

/-- 相干版永远不差于测量版（在确定性假设下），且 `p ≥ 2` 时严格更好。 -/
theorem coherent_ge_incoherent {p Q : ℕ} (hp : 1 ≤ p) (hQ : 0 < Q) :
    1 / (Q : ℝ) ≤ (p : ℝ) / (Q : ℝ) := by
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  apply div_le_div_of_nonneg_right _ (le_of_lt hQ')
  linarith

end G11
