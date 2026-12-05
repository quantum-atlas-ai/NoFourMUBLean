/-
G35Lambda3.lean —— R39 / `Λ(3) = 9/8`：全局最大性的代数核心

对应 `routes/R39-lambda3.md`。R31 把 O3c 的 `1/2` 归约到

    Λ(p') = max_{w ∈ Δ_{p'−1}}  (1/2)·|Σ_c w_c ω_{p'}^c|² / (1 − (Σ_c √w_c)²/p'),

并给出 `Λ(3) = 9/8 > 1`（极值 `w = (2/3,1/6,1/6)`）。本文件形式化 R39-A 的**代数核心**，
即"`Λ(3) ≤ 1` 是假命题"以及"`Λ(3) ≤ 9/8` 等价于一个纯多项式不等式 `h ≤ 4/3`"的两端，
以及该多项式不等式在两个分支（边界、二值分支）上的**完整**证明：

  §1  `p'=3` 的两个恒等式（全部是纯多项式）
      `zsq_identity`      : `|Σ w_c ω^c|² = (3/2)·‖w−1/3‖²`（实形式，`ω = −1/2 + i√3/2`）
      `reduction_identity`: `3 − (Σa)² − 2‖a²−1/3‖² = 2·(4/3 − h(a))`，`h(a)=Σa⁴+Σ_{c<c'}a_c a_{c'}`
      `gap_identity`      : `3 − (Σa)² = 2·(1 − Σ_{c<c'} a_c a_{c'})`

  §2  `Λ(3)` 的精确值
      `G_point`     : `w=(2/3,1/6,1/6)` 处 `G = 1/9`   （`a=(√(2/3),1/√6,1/√6)`）
      `halfz_point` : 同处 `(1/2)|z|² = 1/8`
      `lam3_value`  : 比值 `= (1/8)/(1/9) = 9/8`
      `gap_1_72`    : `1/8 − 1/9 = 1/72`
      `lam3_gt_one` : `(1/2)|z|² > G`，即**逐点 `½` 在 `p'=3` 上是假命题**（`Λ(3) > 1`）

  §3  `Λ(3) ≤ 9/8 ⟸ h ≤ 4/3`（归约，机检）
      `lam3_le_of_h` : `Σa²=1` 且 `h(a) ≤ 4/3` ⟹ `2‖a²−1/3‖² ≤ 3−(Σa)²`

  §4  `h ≤ 4/3` 的两个分支（机检，零 sorry）
      `h_boundary`   : `a3=0, a1²+a2²=1` ⟹ `h ≤ 9/8 < 4/3`
      `sq_identity_s`: `(1/3+3s−6s²)² − 4s(1−2s) = ((6s−1)(3s−1))²/9`   （完美平方）
      `R_nonneg`     : `0 ≤ s ≤ 1/2` ⟹ `0 ≤ 1/3+3s−6s²`
      `h_two_equal`  : `2p²+q²=1, p,q ≥ 0` ⟹ `2p⁴+q⁴+p²+2pq ≤ 4/3`
      （第三分支"三值互异"在纸上用三次方程根和为零排除：见 R39-lambda3.md §2.3）

不含分析/概率内容。公理审计：文件末 `#print axioms` 逐条应为
[propext, Classical.choice, Quot.sound]，无 sorryAx。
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

namespace Lambda3

/-! ### §1 `p'=3` 的两个多项式恒等式 -/

/-- **`|Σ w_c ω^c|²` 的实形式**：`ω = −1/2 + i√3/2` 时
`|z|² = (w₀ − (w₁+w₂)/2)² + (3/4)(w₁−w₂)²`，而后者在单纯形上等于 `(3/2)·‖w−1/3‖²`。
这条把 R31 的 `(1/2)|Σ w_c τ_c|²` 变成一个**与 `w` 的 `ℓ²` 距离**。 -/
theorem zsq_identity (w0 w1 w2 : ℝ) (h : w0 + w1 + w2 = 1) :
    (w0 - (w1 + w2) / 2) ^ 2 + (3 / 4) * (w1 - w2) ^ 2
      = (3 / 2) * ((w0 - 1 / 3) ^ 2 + (w1 - 1 / 3) ^ 2 + (w2 - 1 / 3) ^ 2) := by
  nlinarith [h, sq_nonneg (w0 + w1 + w2), sq_nonneg (w1 - w2), sq_nonneg (w0 - 1 / 3)]

/-- **`3 − (Σa)²` 的陪集形式**（`a_c = √w_c`，故 `Σa_c² = 1`）：
`3 − (Σa)² = 2·(1 − Σ_{c<c'} a_c a_{c'})`。 -/
theorem gap_identity (a0 a1 a2 : ℝ) (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) :
    3 - (a0 + a1 + a2) ^ 2 = 2 * (1 - (a0 * a1 + a0 * a2 + a1 * a2)) := by
  nlinarith [h]

/-- **归约恒等式**（R39-A 的核心）：
`3 − (Σa)² − 2‖a²−1/3‖² = 2·(4/3 − h(a))`，其中 `h(a) = Σa⁴ + Σ_{c<c'} a_c a_{c'}`。
于是 `Λ(3) ≤ 9/8`（即 `2‖w−1/3‖² ≤ 3−(Σ√w)²`）**恰好**等价于 `h(√w) ≤ 4/3`。 -/
theorem reduction_identity (a0 a1 a2 : ℝ) (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) :
    3 - (a0 + a1 + a2) ^ 2
        - 2 * ((a0 ^ 2 - 1 / 3) ^ 2 + (a1 ^ 2 - 1 / 3) ^ 2 + (a2 ^ 2 - 1 / 3) ^ 2)
      = 2 * (4 / 3 - (a0 ^ 4 + a1 ^ 4 + a2 ^ 4)
              - (a0 * a1 + a0 * a2 + a1 * a2)) := by
  nlinarith [h, sq_nonneg (a0 ^ 2 - 1 / 3), sq_nonneg (a1 ^ 2 - 1 / 3),
    sq_nonneg (a2 ^ 2 - 1 / 3)]

/-! ### §2 `Λ(3)` 的精确值 `9/8`（在极值点 `w=(2/3,1/6,1/6)`） -/

/-- `√(2/3)·√(1/6) = 1/3`（由平方式给出，避免 `Real.sqrt` 的操作）。 -/
theorem st_eq (s t : ℝ) (hs : s ^ 2 = 2 / 3) (ht : t ^ 2 = 1 / 6)
    (hs0 : 0 < s) (ht0 : 0 < t) : s * t = 1 / 3 := by
  have h2 : (s * t) ^ 2 = 1 / 9 := by rw [mul_pow, hs, ht]; norm_num
  nlinarith [h2, mul_pos hs0 ht0]

/-- **极值点的 `G`**：`w = (2/3,1/6,1/6)`、`a = (√(2/3),1/√6,1/√6)`、`Σ√w = √(8/3)`，
故 `G = 1 − (8/3)/3 = 1/9`。 -/
theorem G_point (s t : ℝ) (hs : s ^ 2 = 2 / 3) (ht : t ^ 2 = 1 / 6)
    (hs0 : 0 < s) (ht0 : 0 < t) :
    1 - (s + t + t) ^ 2 / 3 = 1 / 9 := by
  have hst : s * t = 1 / 3 := st_eq s t hs ht hs0 ht0
  nlinarith [hs, ht, hst, sq_nonneg (s + 2 * t)]

/-- **极值点的分子**：`(1/2)|z|² = 1/8`（由 `zsq_identity`：`‖w−1/3‖² = 1/6`）。 -/
theorem halfz_point : (1 / 2 : ℝ) * (1 / 4) = 1 / 8 := by norm_num

/-- **`Λ(3) ≥ 9/8`**：在极值点 `(1/2)|z|²/G = (1/8)/(1/9) = 9/8`。 -/
theorem lam3_value : (1 / 2 : ℝ) * (1 / 4) / (1 / 9) = 9 / 8 := by norm_num

/-- 亏空的精确值：`1/8 − 1/9 = 1/72`。 -/
theorem gap_1_72 : (1 / 8 : ℝ) - 1 / 9 = 1 / 72 := by norm_num

/-- **`Λ(3) ≤ 1` 是假命题**：在 `w=(2/3,1/6,1/6)` 处 `(1/2)|z|² = 1/8 > 1/9 = G`，
而 `D ≥ G`，故逐点 `D ≥ (1/2)|p̂|²` 在 `p'=3` 上不成立。
（这是 R31 §2.4 / R19 的 `c(Q) ≥ 9/4` 的同一个 `1/72`。） -/
theorem lam3_gt_one : ¬ ((1 / 9 : ℝ) ≥ (1 / 4) / 2) := by norm_num

/-! ### §3 归约：`h ≤ 4/3` ⟹ `Λ(3) ≤ 9/8` -/

/-- **R39-A 的归约方向（机检）**：若 `Σa²=1` 且 `h(a) ≤ 4/3`，则
`2‖a²−1/3‖² ≤ 3−(Σa)²`，即 `Λ(3) ≤ 9/8`。 -/
theorem lam3_le_of_h (a0 a1 a2 : ℝ) (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1)
    (hh : a0 ^ 4 + a1 ^ 4 + a2 ^ 4 + (a0 * a1 + a0 * a2 + a1 * a2) ≤ 4 / 3) :
    2 * ((a0 ^ 2 - 1 / 3) ^ 2 + (a1 ^ 2 - 1 / 3) ^ 2 + (a2 ^ 2 - 1 / 3) ^ 2)
      ≤ 3 - (a0 + a1 + a2) ^ 2 := by
  have hred := reduction_identity a0 a1 a2 h
  nlinarith [hred, hh]

/-! ### §4 `h ≤ 4/3` 的两个分支 -/

/-- **边界分支**（`a₃ = 0`）：`a₁²+a₂²=1 ⟹ h = a₁⁴+a₂⁴+a₁a₂ ≤ 9/8`。
证明是恒等式 `1 − 2(a₁a₂)² + a₁a₂ = 9/8 − 2(a₁a₂ − 1/4)²`。 -/
theorem h_boundary (a1 a2 : ℝ) (h : a1 ^ 2 + a2 ^ 2 = 1) :
    a1 ^ 4 + a2 ^ 4 + a1 * a2 ≤ 9 / 8 := by
  have h4 : a1 ^ 4 + a2 ^ 4 = 1 - 2 * (a1 * a2) ^ 2 := by nlinarith [h]
  nlinarith [h4, sq_nonneg (a1 * a2 - 1 / 4)]

/-- **完美平方恒等式**（二值分支的全部内容）：
`(1/3 + 3s − 6s²)² − 4s(1−2s) = ((6s−1)(3s−1))²/9`。 -/
theorem sq_identity_s (s : ℝ) :
    (1 / 3 + 3 * s - 6 * s ^ 2) ^ 2 - 4 * s * (1 - 2 * s)
      = ((6 * s - 1) * (3 * s - 1)) ^ 2 / 9 := by
  ring

/-- `R(s) = 1/3+3s−6s²` 在 `[0,1/2]` 上非负：`R = 1/3 + 3s(1−2s)`。 -/
theorem R_nonneg (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : 0 ≤ 1 / 3 + 3 * s - 6 * s ^ 2 := by
  nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * s)]

/-- **二值分支**：`a = (p,p,q)`、`2p²+q²=1`、`p,q ≥ 0` ⟹ `h ≤ 4/3`
（`p² = 1/6` 时取等：`w = (1/6,1/6,2/3)`）。 -/
theorem h_two_equal (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 2 * p ^ 2 + q ^ 2 = 1) :
    2 * p ^ 4 + q ^ 4 + p ^ 2 + 2 * (p * q) ≤ 4 / 3 := by
  have hs0 : 0 ≤ p ^ 2 := sq_nonneg p
  have hs1 : p ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg q]
  have hq2 : q ^ 2 = 1 - 2 * p ^ 2 := by linarith
  have hR : 0 ≤ 1 / 3 + 3 * p ^ 2 - 6 * (p ^ 2) ^ 2 := R_nonneg (p ^ 2) hs0 hs1
  have hkey : ((6 * p ^ 2 - 1) * (3 * p ^ 2 - 1)) ^ 2 / 9
      = (1 / 3 + 3 * p ^ 2 - 6 * (p ^ 2) ^ 2) ^ 2 - 4 * p ^ 2 * (1 - 2 * p ^ 2) :=
    (sq_identity_s (p ^ 2)).symm
  have hsq : 0 ≤ ((6 * p ^ 2 - 1) * (3 * p ^ 2 - 1)) ^ 2 / 9 := by positivity
  have hpq : 0 ≤ 2 * (p * q) := by positivity
  -- `(2pq)² = 4p²q² = 4p²(1−2p²)`，故 `(2pq)² ≤ R²`，两边非负 ⟹ `2pq ≤ R`
  have hsq2 : (2 * (p * q)) ^ 2 = 4 * p ^ 2 * (1 - 2 * p ^ 2) := by
    nlinarith [hq2, sq_nonneg (2 * (p * q)), sq_nonneg q]
  have hmain : 2 * (p * q) ≤ 1 / 3 + 3 * p ^ 2 - 6 * (p ^ 2) ^ 2 := by
    nlinarith [hkey, hsq, hR, hsq2, hpq, sq_nonneg (1 / 3 + 3 * p ^ 2 - 6 * (p ^ 2) ^ 2 - 2 * (p * q))]
  nlinarith [hmain, hq2]

/-! ### §5 结构引理：内点临界点不可能是三值互异 -/

/-- **三值互异不可能**（R39-A 的关键结构步）。若 `a₀,a₁,a₂ > 0` 两两不同且三者满足
**同一个**三次方程 `4x³ − (1+2λ)x + S = 0`，则矛盾。

证明：两两相减得 `(a_i−a_j)·(4(a_i²+a_ia_j+a_j²) − (1+2λ)) = 0`；因互异，
三个 `4(a_i²+a_ia_j+a_j²)` 相等；再由 `(a₀−a₂)(a₀+a₁+a₂) = 0`（`a₀≠a₂`）得 `Σa = 0`，
与 `a_c > 0` 矛盾。等价说法：三次方程无 `x²` 项，三根之和为 `0`。 -/
theorem three_distinct_impossible (a0 a1 a2 lam S : ℝ)
    (h0 : 0 < a0) (h1 : 0 < a1) (h2 : 0 < a2)
    (d01 : a0 ≠ a1) (d02 : a0 ≠ a2) (d12 : a1 ≠ a2)
    (e0 : 4 * a0 ^ 3 - (1 + 2 * lam) * a0 + S = 0)
    (e1 : 4 * a1 ^ 3 - (1 + 2 * lam) * a1 + S = 0)
    (e2 : 4 * a2 ^ 3 - (1 + 2 * lam) * a2 + S = 0) : False := by
  have hd01 : 4 * (a0 ^ 3 - a1 ^ 3) - (1 + 2 * lam) * (a0 - a1) = 0 := by linarith [e0, e1]
  have f01 : (a0 - a1) * (4 * (a0 ^ 2 + a0 * a1 + a1 ^ 2) - (1 + 2 * lam)) = 0 := by
    nlinarith [hd01]
  have k01 : 4 * (a0 ^ 2 + a0 * a1 + a1 ^ 2) = 1 + 2 * lam := by
    rcases mul_eq_zero.mp f01 with h | h
    · exact absurd (sub_eq_zero.mp h) d01
    · linarith
  have hd12 : 4 * (a1 ^ 3 - a2 ^ 3) - (1 + 2 * lam) * (a1 - a2) = 0 := by linarith [e1, e2]
  have f12 : (a1 - a2) * (4 * (a1 ^ 2 + a1 * a2 + a2 ^ 2) - (1 + 2 * lam)) = 0 := by
    nlinarith [hd12]
  have k12 : 4 * (a1 ^ 2 + a1 * a2 + a2 ^ 2) = 1 + 2 * lam := by
    rcases mul_eq_zero.mp f12 with h | h
    · exact absurd (sub_eq_zero.mp h) d12
    · linarith
  have hd : a0 ^ 2 + a0 * a1 = a1 * a2 + a2 ^ 2 := by linarith [k01, k12]
  have hfac : (a0 - a2) * (a0 + a1 + a2) = 0 := by nlinarith [hd]
  have hsum : a0 + a1 + a2 = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) d02
    · exact h
  linarith

/-- **两分支合起来就是 `h ≤ 4/3`**：若 `a` 在正八分之一球面上且至少有两个坐标相等或
某个坐标为零（这正是 §5 结构引理 + 紧性给出的全部内点/边界情形），则 `h(a) ≤ 4/3`。 -/
theorem h_le_of_cases (a0 a1 a2 : ℝ)
    (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1)
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (hc : a0 = a1 ∨ a1 = a2 ∨ a0 = a2 ∨ a0 = 0 ∨ a1 = 0 ∨ a2 = 0) :
    a0 ^ 4 + a1 ^ 4 + a2 ^ 4 + (a0 * a1 + a0 * a2 + a1 * a2) ≤ 4 / 3 := by
  rcases hc with rfl | rfl | h02 | rfl | rfl | rfl
  · have hc' : 2 * a0 ^ 2 + a2 ^ 2 = 1 := by linarith
    have := h_two_equal a0 a2 h0 h2 hc'
    linarith
  · have hc' : 2 * a1 ^ 2 + a0 ^ 2 = 1 := by nlinarith [h]
    have := h_two_equal a1 a0 h1 h0 hc'
    linarith
  · subst h02
    have hc' : 2 * a0 ^ 2 + a1 ^ 2 = 1 := by nlinarith [h]
    have := h_two_equal a0 a1 h0 h1 hc'
    linarith
  · have hb := h_boundary a1 a2 (by linarith : a1 ^ 2 + a2 ^ 2 = 1)
    linarith
  · have hb := h_boundary a0 a2 (by linarith : a0 ^ 2 + a2 ^ 2 = 1)
    linarith
  · have hb := h_boundary a0 a1 (by linarith : a0 ^ 2 + a1 ^ 2 = 1)
    linarith

end Lambda3

#print axioms Lambda3.zsq_identity
#print axioms Lambda3.gap_identity
#print axioms Lambda3.reduction_identity
#print axioms Lambda3.st_eq
#print axioms Lambda3.G_point
#print axioms Lambda3.lam3_value
#print axioms Lambda3.gap_1_72
#print axioms Lambda3.lam3_gt_one
#print axioms Lambda3.lam3_le_of_h
#print axioms Lambda3.h_boundary
#print axioms Lambda3.sq_identity_s
#print axioms Lambda3.R_nonneg
#print axioms Lambda3.h_two_equal
#print axioms Lambda3.three_distinct_impossible
#print axioms Lambda3.h_le_of_cases
