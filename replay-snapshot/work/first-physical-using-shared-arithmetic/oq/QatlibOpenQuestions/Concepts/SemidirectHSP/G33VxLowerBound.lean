/-
G33VxLowerBound.lean —— R37 / "`V_x` 的门数下界" 的 Lean 侧（零 sorry）

对应 `routes/R37-vx-lower-bound.md`。本文件只放**代数/谱核**，不放任何复杂度陈述：

* 谱（引理 R37-S）：`V_x = Σ_c η_c^{-1/2}|1_c⟩⟨c|` 是**等距** ⟹ `‖V‖²_HS = K`、
  全部列范数 = 1、条件数恒 1。逐元核 = `amp_sq`，装配 = `isometry_norm_sq`。
  推论：**任何基无关的谱泛函（条件数/谱隙/‖V‖）在这里都是常数**。
* 平坦族（§6 族 2）：`η_c ≡ μ` 且 `Kμ = dim` ⟹ 目标态 = 均匀叠加（`flat_state_uniform`）。
* 谱的**无集中性**（§5 O3/O4 的结构面）：`Σ_c (√η_c)² = dim`（`parseval_flat`）——
  傅立叶侧是"完全平坦"，所以集中型/degree 型工具读不出 `η` 的不均匀。
* 定理 R37-L2 的两步：
  (a) **非二进纯算术**（`not_dyadic`, `prob_not_dyadic`）：`p` 奇素、`p ∣ X` ⟹
      目标概率 `1/X` **不是**二进有理数。这里没有证明门集 `M₀` 的所有输出概率
      都是二进有理数；该推断在含 `QFT_{odd}` 的原模型中不成立，连 `H·T·H` 也给出
      非二进概率。因此不得从本条推出 `M₀` 中精确制备不可能或门数下界；见 R37 订正。
  (b) **分辨率换算**（`resolution`）：由 `|a/2^T − 1/X| ≥ 1/(2^T X)` 与态的 `ε`-精度
      得 `2^T ≥ 1/(X(2ε/√X+ε²))`。
* 族 4（等 `x` 的二项式闭式）的算术：`binom_total`、`fiber_partition`。

未形式化（诚实）：任何"门数"陈述（复杂度/模型语义）、`ε`-近似的概率论、以及
"`1/√(η·m^N) ∉ Z[1/√2,i]` ⟹ 该环外的门被需要"这类元数学。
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

namespace G33VxLowerBound

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

/-! ## 1. 谱核：`V_x` 是等距 -/

/-- 逐元：`η > 0` 时 `(1/√η)² = 1/η`（`V` 的矩阵元模方）。 -/
theorem amp_sq {η : ℝ} (hη : 0 < η) : (1 / Real.sqrt η) ^ 2 = 1 / η := by
  rw [div_pow, one_pow, Real.sq_sqrt hη.le]

/-- 列范数恒 1：`η · (1/√η)² = 1`。 -/
theorem col_norm_one {η : ℝ} (hη : 0 < η) : η * (1 / Real.sqrt η) ^ 2 = 1 := by
  rw [amp_sq hη, mul_one_div, div_self hη.ne']

/-- `‖V‖²_HS = Σ_c η_c·(1/√η_c)² = K`：等距性的装配形式（`V_x†V_x = I_K`）。 -/
theorem isometry_norm_sq (K : ℕ) (η : Fin K → ℝ) (hη : ∀ c, 0 < η c) :
    ∑ c, η c * (1 / Real.sqrt (η c)) ^ 2 = (K : ℝ) := by
  have h : ∀ c, η c * (1 / Real.sqrt (η c)) ^ 2 = 1 := fun c => col_norm_one (hη c)
  calc ∑ c, η c * (1 / Real.sqrt (η c)) ^ 2 = ∑ _c : Fin K, (1 : ℝ) :=
        Finset.sum_congr rfl (fun c _ => h c)
    _ = (K : ℝ) := by simp

/-- 列范数对 `η` 单调：`0 < η_min ≤ η_c ⟹ 1/η_c ≤ 1/η_min`。
（等距 ⟹ 谱不随 `η` 变；唯一随 `η` 变的是**矩阵元** `1/√η_c` 的比值 `√(η_max/η_min)`。） -/
theorem elem_mono {ηmin ηc : ℝ} (h : 0 < ηmin) (hle : ηmin ≤ ηc) :
    1 / ηc ≤ 1 / ηmin :=
  one_div_le_one_div_of_le h hle

/-- 平坦族：`η ≡ μ` 且 `Kμ = dim` ⟹ 归一化目标振幅 `1/√(μK)` 恰是均匀振幅 `1/√dim`。
（`A8`（`η=(2,2)`）就是这一族：态制备 `T = 0`。） -/
theorem flat_state_uniform {μ : ℝ} {K : ℕ} {dim : ℝ} (_hμ : 0 < μ)
    (h : (K : ℝ) * μ = dim) :
    1 / Real.sqrt (μ * K) = 1 / Real.sqrt dim := by
  rw [mul_comm μ (K : ℝ), h]

/-- 谱的**无集中性**：`Σ_c (√η_c)² = Σ_c η_c = dim`。
即傅立叶侧（`d`-基）的目录就是 `√η_c` 本身，**完全平坦**，没有可用的"集中/稀疏"结构。 -/
theorem parseval_flat {K : ℕ} (η : Fin K → ℝ) (hη : ∀ c, 0 ≤ η c) (dim : ℝ)
    (hsum : ∑ c, η c = dim) :
    ∑ c, (Real.sqrt (η c)) ^ 2 = dim := by
  simpa [Real.sq_sqrt (hη _)] using hsum

/-! ## 2. 定理 R37-L2 (a)：非二进性

`p` 奇素且 `p ∣ X` ⟹ `X ∤ 2^T` ⟹ 任何二进有理数 `a/2^T` 都不等于 `1/X`。
在靶子上取 `X := η_c·K`（目标态 `|S_x⟩/√K` 在类 `c` 上的基**概率的倒数**），
而 `M₀` 的每个门的矩阵元都在 `Z[1/√2, i]` 里，故 `T` 个门之后每个概率都是 `a/2^T`。 -/

/-- **核心**：`p` 奇素、`p ∣ X` ⟹ `a·X ≠ 2^j`（`X` 带奇素因子 ⟹ `X ∤ 2^j`）。 -/
theorem not_dyadic {p X : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hX : p ∣ X) (a j : ℕ) :
    a * X ≠ 2 ^ j := by
  intro h
  have hdvd : p ∣ a * X := dvd_mul_of_dvd_right hX a
  rw [h] at hdvd
  have hp2dvd : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have := Nat.le_of_dvd (by norm_num : 0 < 2) hp2dvd
  omega

/-- `ℚ` 形式：`a/2^j ≠ 1/X`（`X > 0`）。这是“目标概率不可能精确”的陈述。 -/
theorem prob_not_dyadic {p X : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hX : p ∣ X) (hX0 : 0 < X)
    (a : ℤ) (j : ℕ) :
    (a : ℚ) / 2 ^ j ≠ 1 / ((X : ℕ) : ℚ) := by
  intro h
  have hXq : ((X : ℕ) : ℚ) ≠ 0 := by
    have : (0 : ℚ) < ((X : ℕ) : ℚ) := by exact_mod_cast hX0
    exact ne_of_gt this
  have h2j : (2 : ℚ) ^ j ≠ 0 := by positivity
  -- 交叉相乘：`a·X = 2^j`（在 ℚ 里）
  have hmain : (a : ℚ) * ((X : ℕ) : ℚ) = (2 : ℚ) ^ j := by
    rw [div_eq_div_iff h2j hXq] at h
    simpa using h
  -- 降到 ℤ
  have hZ : a * ((X : ℕ) : ℤ) = (2 : ℤ) ^ j := by
    have hc : ((a * ((X : ℕ) : ℤ) : ℤ) : ℚ) = (((2 : ℤ) ^ j : ℤ) : ℚ) := by
      push_cast
      push_cast at hmain
      exact hmain
    exact_mod_cast hc
  -- 取 natAbs 回到 ℕ，与 `not_dyadic` 矛盾
  have hnat : a.natAbs * X = 2 ^ j := by
    have h1 := congrArg Int.natAbs hZ
    rw [Int.natAbs_mul, Int.natAbs_pow] at h1
    simpa using h1
  exact not_dyadic hp hp2 hX a.natAbs j hnat

/-! ## 3. 定理 R37-L2 (b)：分辨率换算

由 (a)：`|a/2^T − 1/X| = |aX − 2^T|/(2^T X) ≥ 1/(2^T X)`（分子是非零整数）。
由态的 `ε`-精度：`|p(b) − 1/X| ≤ 2ε/√X + ε²`（`|amp| = 1/√X`）。
合并：`1/(2^T X) ≤ 2ε/√X + ε²` ⟹ `2^T ≥ 1/(X(2ε/√X + ε²))`。下面把最后一步写成纯代数。 -/

/-- 分辨率换算：`1/(D·X) ≤ A ⟹ 1/(X·A) ≤ D`（`A = 2ε/√X + ε² > 0`）。 -/
theorem resolution {X ε D : ℝ} (hX : 0 < X) (hε : 0 < ε) (hD : 0 < D)
    (h : 1 / (D * X) ≤ 2 * ε / Real.sqrt X + ε ^ 2) :
    1 / (X * (2 * ε / Real.sqrt X + ε ^ 2)) ≤ D := by
  have hA : (0 : ℝ) < 2 * ε / Real.sqrt X + ε ^ 2 := by positivity
  have h' : 1 ≤ (2 * ε / Real.sqrt X + ε ^ 2) * (D * X) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < D * X)] at h
    simpa using h
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < X * (2 * ε / Real.sqrt X + ε ^ 2))]
  calc (1 : ℝ) ≤ (2 * ε / Real.sqrt X + ε ^ 2) * (D * X) := h'
    _ = D * (X * (2 * ε / Real.sqrt X + ε ^ 2)) := by ring

/-- 同一条界取 `X ≥ dim = m^N`（取 `η_max` 的类，`X = η_max·K ≥ m^N` 由 AM-GM）：
给出 `T ≳ ½·N·log₂ m` 的算术形状。这里只写下界里最常用的一次代入：`X = m^N` 时
`1/(2ε√X + ε²X) = 1/(2ε·m^{N/2} + ε²m^N)`。 -/
theorem resolution_at_dim {m N : ℕ} {ε D : ℝ} (hm : 0 < m) (_hN : 0 < N) (hε : 0 < ε)
    (hD : 0 < D)
    (h : 1 / (D * ((m : ℝ) ^ N)) ≤ 2 * ε / Real.sqrt ((m : ℝ) ^ N) + ε ^ 2) :
    1 / ((m : ℝ) ^ N * (2 * ε / Real.sqrt ((m : ℝ) ^ N) + ε ^ 2)) ≤ D := by
  have hX : 0 < (m : ℝ) ^ N := by
    have : 0 < (m : ℝ) := by exact_mod_cast hm
    positivity
  exact resolution hX hε hD h

/-! ## 4. 族 4 的算术：等 `x` + 周期 2 的二项式闭式 -/

/-- `Σ_{j≤N} C(N,j) = 2^N`：桶的**总和**（每个 `b` 落在一个 `#odd` 桶里）。 -/
theorem binom_total (N : ℕ) : ∑ j ∈ Finset.range (N + 1), N.choose j = 2 ^ N :=
  Nat.sum_range_choose N

/-- 按 `j mod q` 的桶划分：`Σ_c #{j ≤ N : j%q = c} = N+1`（每个桶非空、互不相交）。
族 4 里 `n_c = Σ_{j≡c}C(N,j)`，本定理是其"分母"。 -/
theorem fiber_partition (N q : ℕ) (hq : 0 < q) :
    ∑ c ∈ Finset.range q, ((Finset.range (N + 1)).filter (fun j => j % q = c)).card = N + 1 := by
  have H : ∀ j ∈ Finset.range (N + 1), j % q ∈ Finset.range q :=
    fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have := Finset.card_eq_sum_card_fiberwise (s := Finset.range (N + 1)) (t := Finset.range q)
    (f := fun j => j % q) H
  simpa using this.symm

/-! ## 5. 公理检查 -/

#print axioms amp_sq
#print axioms col_norm_one
#print axioms isometry_norm_sq
#print axioms elem_mono
#print axioms flat_state_uniform
#print axioms parseval_flat
#print axioms not_dyadic
#print axioms prob_not_dyadic
#print axioms resolution
#print axioms resolution_at_dim
#print axioms binom_total
#print axioms fiber_partition

end G33VxLowerBound
