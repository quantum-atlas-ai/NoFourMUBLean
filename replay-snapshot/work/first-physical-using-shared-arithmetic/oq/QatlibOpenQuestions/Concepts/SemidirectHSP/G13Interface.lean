/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# G13 · 形式化侧收尾：谱分解打包、`tr(AB) ≥ 0`、YKL 充分性、命题 F 的计数核心

对应任务：assess round 5 列出的形式化侧剩余缺口（draft §5.3 最后一段）。
本文件补四处，全部**证**出来（无未证占位、公理仅标准三项）：

1. **§1 `SpecData` 的存在性**：从任意 Hermitian 半正定 `S` 用
   `Matrix.IsHermitian.spectral_theorem`（本版 Mathlib 实际签名见下）打包出
   `G12.SpecData S`；于是 `G12.toPGMRoot` 给出 `G4Interface.PGMRoot S`——
   `G4Interface.lean` 头部「存在性未证」的注释随之过时（已在那边改一行）。
   用到的 Mathlib 名字：
   * `Matrix.IsHermitian.spectral_theorem`（`Mathlib.Analysis.Matrix.Spectrum`）
   * `Unitary.conjStarAlgAut_apply`：`U * x * star U`
   * `Unitary.coe_star_mul_self` + `Matrix.star_eq_conjTranspose`：`Uᴴ * U = 1`
   * `Matrix.PosSemidef.eigenvalues_nonneg`

2. **§2 `tr(AB) ≥ 0`（`A, B ⪰ 0`，实部形式）**：Mathlib **没有**现成引理
   （`import` 范围内 `grep trace_mul_nonneg` 无命中；只有 `PosSemidef.trace_nonneg`
   与 `trace_conjTranspose_mul_self_eq_zero_iff`）。本文件用 `A` 的谱分解
   （`U diag(d) Uᴴ`）+ `trace_mul_cycle/trace_mul_comm` + `diagonal_mul` 自证。
   顺带得到「矩阵序 ⟹ 迹比较」：`Q - P ⪰ 0 ⟹ re tr(AP) ≤ re tr(AQ)`。

3. **§3 YKL 充分性本体**：`Σ_d ρ_d E_d ⪰ ρ_j (∀ j) ⟹ {E_d} 在均匀先验下最优`
   （矩阵级，结论是 `∑_d re tr(N_d ρ_d) ≤ ∑_d re tr(E_d ρ_d)` 对一切 POVM `{N_d}`）。
   证明就是 YKL 的迹论证，唯一非平凡输入是 §2。

4. **§4 命题 F 的计数核心**（`P ≤ min(m, Q)/Q`）：把 Cauchy–Schwarz 计数写成
   纯标量定理 `fiber_cauchy_bound`（`(∑ √η)² ≤ min(m, |S|)·m`，用
   `Finset.sum_mul_sq_le_sq_mul_sq`），再加装配定理 `propF_formula_bound`
   （先验公式 `P = (Q²m)⁻¹ ∑_x (∑_s √η_{x,s})²` = Theorem 40′/40″ 的公式形状）。

**依赖声明（诚实分级）**：§1–§3 是 Lean 定理；§4 是**标量/计数层**定理。
把 §4 接到论文的「任意测量」命题 F 还差两步，本文件不声称已完成：
(a) 公式 `P = (Q²m)⁻¹ ∑_x (∑_s √η)²` 来自 `G1N6.theorem40`（已证，但本文件的
`η`-表与 `G1N6` 的 `perHypPhase` 之间的**逐纤维重数簿记/基变换**未做）；
(b) 「任意测量 ≤ PGM」需要 PGM 满足 §3 的 YKL 条件（`Σ ρ_d E_d ⪰ ρ_j`）——这正是
R11 的 YKL (i)/(ii) 内核，仍未形式化（本文件只给「若满足则最优」的充分性方向）。
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import QatlibOpenQuestions.Concepts.SemidirectHSP.G4Interface
public import QatlibOpenQuestions.Concepts.SemidirectHSP.G12PGMOperator

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

open Matrix
open scoped ComplexOrder

namespace G13

noncomputable section

variable {n : Type*} [Fintype n] [_decidableN : DecidableEq n]

/-! ## 1. 谱分解打包：`G12.SpecData` 的存在性

`G12.SpecData S` 的字段是 `(U, d, UᴴU = 1, d ≥ 0, S = U·diag d·Uᴴ)`。
给定 `hS : S.PosSemidef`，取 `U := hS.1.eigenvectorUnitary`、`d := hS.1.eigenvalues`。 -/

/-- **`SpecData` 存在**：任意 Hermitian 半正定矩阵都有谱分解数据。 -/
theorem specData_exists {S : Matrix n n ℂ} (hS : S.PosSemidef) :
    Nonempty (G12.SpecData S) := by
  classical
  have hh : S.IsHermitian := hS.1
  refine ⟨(hh.eigenvectorUnitary : Matrix n n ℂ), hh.eigenvalues, ?_, ?_, ?_⟩
  · -- `Uᴴ * U = 1`
    have h := Unitary.coe_star_mul_self hh.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose] at h
  · -- `d ≥ 0`
    intro i
    exact hS.eigenvalues_nonneg i
  · -- `S = U · diag d · Uᴴ`
    conv_lhs => rw [hh.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    simp only [Function.comp_apply, RCLike.ofReal]
    rfl

/-- **`SpecData` 的非计算选择**（`Classical.choice` 打包）。 -/
def specDataOf {S : Matrix n n ℂ} (hS : S.PosSemidef) : G12.SpecData S :=
  Classical.choice (specData_exists hS)

/-- **`PGMRoot` 的存在性（一般 Hermitian 半正定 `S`）**：
`G12.toPGMRoot` 把谱数据变成 `S^{-1/2}` 接口数据。这条关闭了 `G4Interface.lean`
头部的历史遗留注释。 -/
theorem pgmRoot_exists {S : Matrix n n ℂ} (hS : S.PosSemidef) :
    Nonempty (G4Interface.PGMRoot S) :=
  ⟨G12.toPGMRoot (specDataOf hS)⟩

/-- 具体化的 `PGMRoot`（存在性定理的 `choice` 形式）。 -/
def pgmRootOf {S : Matrix n n ℂ} (hS : S.PosSemidef) : G4Interface.PGMRoot S :=
  G12.toPGMRoot (specDataOf hS)

/-! ## 2. `tr(AB) ≥ 0`（`A, B ⪰ 0`）

Mathlib 里没有 `Matrix.PosSemidef.trace_mul_nonneg`。证明走谱分解：
`tr(AB) = tr(U diag(d) Uᴴ B) = tr(diag(d) · (Uᴴ B U)) = ∑_i d_i (Uᴴ B U)_{ii}`，
其中 `d_i ≥ 0`（`eigenvalues_nonneg`）且 `Uᴴ B U ⪰ 0` 的对角元非负（`diag_nonneg`）。 -/

/-- **谱分解形式**：Hermitian `A` 写成 `U · diag(d) · Uᴴ`，`d` 为实特征值。 -/
theorem isHermitian_eq_diagonal {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ), Uᴴ * U = 1 ∧
      A = U * diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ := by
  classical
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℂ), hA.eigenvalues, ?_, ?_⟩
  · have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose] at h
  · conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    simp only [Function.comp_apply, RCLike.ofReal]
    rfl

/-- **核心引理**：`A ⪰ 0`、`B ⪰ 0` ⟹ `Re tr(AB) ≥ 0`（`A, B` 为 `n × n` 复矩阵）。 -/
theorem trace_mul_re_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ ((A * B).trace).re := by
  classical
  have hh : A.IsHermitian := hA.1
  set U : Matrix n n ℂ := (hh.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hspec : A = U * diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have h1 : A = (hh.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) *
        (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
      conv_lhs => rw [hh.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      simp only [Function.comp_apply, RCLike.ofReal]
      rfl
    conv_lhs => rw [h1]
  -- `C := Uᴴ B U` 半正定
  have hC : (Uᴴ * B * U).PosSemidef := by
    simpa using hB.mul_mul_conjTranspose_same Uᴴ
  -- 迹的循环改写：`tr(AB) = tr(diag(d) · C)`
  have htr : (A * B).trace
      = (diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B * U)).trace := by
    conv_lhs => rw [hspec]
    rw [show U * diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) * Uᴴ * B
          = U * (diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B)) from by
        noncomm_ring]
    rw [Matrix.trace_mul_comm]
    rw [show diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B) * U
          = diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B * U) from by
        noncomm_ring]
  -- 对角 × `C` 的迹 = `∑ d_i C_ii`
  have hdiag : (diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B * U)).trace
      = ∑ i, ((hh.eigenvalues i : ℝ) : ℂ) * (Uᴴ * B * U) i i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [htr, hdiag, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hd : 0 ≤ hh.eigenvalues i := hA.eigenvalues_nonneg i
  have hCii : 0 ≤ ((Uᴴ * B * U) i i).re := by
    have h := hC.diag_nonneg (i := i)
    exact (RCLike.nonneg_iff.mp h).1
  have hmul : 0 ≤ hh.eigenvalues i * ((Uᴴ * B * U) i i).re := mul_nonneg hd hCii
  simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hmul

/-- **矩阵序 ⟹ 迹比较**：`Q - P ⪰ 0` ⟹ `Re tr(AP) ≤ Re tr(AQ)`（`A ⪰ 0`）。 -/
theorem trace_mul_le_of_sub_posSemidef {A P Q : Matrix n n ℂ} (hA : A.PosSemidef)
    (h : (Q - P).PosSemidef) :
    ((A * P).trace).re ≤ ((A * Q).trace).re := by
  have h0 : 0 ≤ ((A * (Q - P)).trace).re := trace_mul_re_nonneg hA h
  have hsplit : A * Q = A * P + A * (Q - P) := by
    rw [Matrix.mul_sub]
    abel
  rw [hsplit, Matrix.trace_add, Complex.add_re]
  linarith

/-- 迹的复共轭交换（`Re tr(AB) = Re tr(BA)` 的精确形式）。 -/
theorem trace_mul_comm_re (A B : Matrix n n ℂ) :
    ((A * B).trace).re = ((B * A).trace).re := by
  rw [Matrix.trace_mul_comm]

/-! ## 3. YKL 充分性本体（矩阵级）

结论：若 `Y := Σ_d ρ_d E_d ⪰ ρ_j`（∀ j）且 `{E_d}` 是 POVM、`{ρ_d}` 是态（皆 PSD），
则对**任意** POVM `{N_d}` 有 `∑_d Re tr(N_d ρ_d) ≤ ∑_d Re tr(E_d ρ_d)`。

证明是 YKL 的三行迹论证：
`∑_j Re tr(N_j ρ_j) ≤ ∑_j Re tr(N_j Y) = Re tr((∑_j N_j) Y) ≤ Re tr(Y) = ∑_j Re tr(ρ_j E_j)`。
第一步与最后一步用 §2（`Y - ρ_j ⪰ 0` 与 `1 - ∑N ⪰ 0`）。 -/

/-- **YKL 充分性**（均匀先验、矩阵级）：`Σ_d ρ_d E_d ⪰ ρ_j` 对一切 `j` ⟹
`{E_d}` 在区分 `{ρ_d}` 时支配一切 POVM。 -/
@[nolint unusedArguments] -- Keep the named `hE` hypothesis in the published interface.
theorem ykl_sufficiency {ι : Type*} [Fintype ι] [Nonempty ι]
    (ρ E : ι → Matrix n n ℂ)
    (hρ : ∀ d, (ρ d).PosSemidef) (hE : ∀ d, (E d).PosSemidef)
    (hykl : ∀ j, (∑ d, ρ d * E d - ρ j).PosSemidef) :
    ∀ N : ι → Matrix n n ℂ, (∀ d, (N d).PosSemidef) →
      (1 - ∑ d, N d).PosSemidef →
      ∑ d, ((N d * ρ d).trace).re ≤ ∑ d, ((E d * ρ d).trace).re := by
  classical
  intro N hN hNsum
  set Y : Matrix n n ℂ := ∑ d, ρ d * E d with hY
  -- `Y ⪰ 0`：取任一 `j₀`，`Y = ρ_{j₀} + (Y - ρ_{j₀})`
  have hYpsd : Y.PosSemidef := by
    obtain ⟨j₀⟩ := (inferInstance : Nonempty ι)
    have h1 : (ρ j₀).PosSemidef := hρ j₀
    have h2 : (Y - ρ j₀).PosSemidef := by
      rw [hY]
      exact hykl j₀
    have h3 : Y = ρ j₀ + (Y - ρ j₀) := by abel
    rw [h3]
    exact h1.add h2
  -- 第一步：`tr(N_j ρ_j) ≤ tr(N_j Y)`
  have hstep : ∀ j, ((N j * ρ j).trace).re ≤ ((N j * Y).trace).re := by
    intro j
    have hsub : (Y - ρ j).PosSemidef := by
      rw [hY]
      exact hykl j
    exact trace_mul_le_of_sub_posSemidef (hN j) hsub
  -- 第二步：`∑_j tr(N_j Y) = tr((∑_j N_j) Y)`
  have hsum : ∑ j, ((N j * Y).trace).re = (((∑ j, N j) * Y).trace).re := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  -- 第三步：`(∑_j N_j) ⪯ 1`，故 `tr((∑N) Y) ≤ tr(Y)`
  have hlast : (((∑ j, N j) * Y).trace).re ≤ (Y.trace).re := by
    have hcomp : 0 ≤ (((1 : Matrix n n ℂ) - ∑ j, N j) * Y).trace.re :=
      trace_mul_re_nonneg hNsum hYpsd
    have hsplit : (∑ j, N j) * Y = Y - ((1 : Matrix n n ℂ) - ∑ j, N j) * Y := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      abel
    rw [hsplit, Matrix.trace_sub, Complex.sub_re]
    linarith
  -- 收尾：`tr(Y) = ∑_j tr(ρ_j E_j) = ∑_j tr(E_j ρ_j)`
  have hYtr : (Y.trace).re = ∑ j, ((E j * ρ j).trace).re := by
    rw [hY, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => (trace_mul_comm_re (ρ j) (E j))
  calc ∑ d, ((N d * ρ d).trace).re
      ≤ ∑ d, ((N d * Y).trace).re := Finset.sum_le_sum fun j _ => hstep j
    _ = (((∑ d, N d) * Y).trace).re := hsum
    _ ≤ (Y.trace).re := hlast
    _ = ∑ d, ((E d * ρ d).trace).re := hYtr

/-! ### 3.1 应用侧说明

`G4Interface.pgmEffect_sum` 已证 `∑_d E_d = P` 且 `P` 是正交投影；对 `G12` 的
`supportProj`，`1 - P` 的 `PosSemidef` 需要 `P` 的谱数据（`P = U diag(lam) Uᴴ`，
`lam ∈ {0,1}`），本文件不重复构造，只把它记为 `ykl_sufficiency` 的**可检验前提**
`hNsum`（POVM 完备性）。这是 `Theorem 41″` 剩余的唯一接口性缺口：
「PGM 满足 `Σ ρ_d E_d ⪰ ρ_j`」本身（R11 的 YKL (i)/(ii)）仍是纸面。

## 4. 命题 F 的计数核心：`P ≤ min(m, Q)/Q`

论文的推导是三步：最优性（Theorem 41″）⟹ 只需算 PGM；PGM 的成功率是
Theorem 40′/40″ 的显式公式；公式的每个 `x`-纤维用 Cauchy–Schwarz 加计数上界。
本节的 `fiber_cauchy_bound` + `propF_formula_bound` 是**第三步**的完整标量证明
（前两步的 Lean 状态见文件头「依赖声明」）。 -/

section PropF

/-- 标量事实：`x = 0` 或 `x ≥ 1` ⟹ `√x ≤ x`（纤维计数 `η_s` 是非负整数）。 -/
theorem sqrt_le_self_of {x : ℝ} (hx : 0 ≤ x) (h : x = 0 ∨ 1 ≤ x) :
    Real.sqrt x ≤ x := by
  rcases h with h0 | h1
  · rw [h0, Real.sqrt_zero]
  · have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    nlinarith [Real.sqrt_nonneg x]

/-- **Cauchy–Schwarz**：`(∑ √η)² ≤ |S| · ∑ η`（`η ≥ 0`）。 -/
theorem sqrt_sum_sq_le_card_mul {S : Type*} [Fintype S] (η : S → ℝ)
    (hη : ∀ s, 0 ≤ η s) :
    (∑ s, Real.sqrt (η s)) ^ 2 ≤ (Fintype.card S : ℝ) * ∑ s, η s := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun s => Real.sqrt (η s)) (g := fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hsq : ∀ s, Real.sqrt (η s) ^ 2 = η s := fun s => Real.sq_sqrt (hη s)
  simpa only [hsq, mul_comm] using h

/-- **计数形式**：`η` 取非负整数值时 `(∑ √η)² ≤ (∑ η)²`。 -/
theorem sqrt_sum_sq_le_sq_sum {S : Type*} [Fintype S] (η : S → ℝ)
    (hη : ∀ s, 0 ≤ η s) (hint : ∀ s, η s = 0 ∨ 1 ≤ η s) :
    (∑ s, Real.sqrt (η s)) ^ 2 ≤ (∑ s, η s) ^ 2 := by
  have hle : ∑ s, Real.sqrt (η s) ≤ ∑ s, η s :=
    Finset.sum_le_sum fun s _ => sqrt_le_self_of (hη s) (hint s)
  have h0 : 0 ≤ ∑ s, Real.sqrt (η s) :=
    Finset.sum_nonneg fun s _ => Real.sqrt_nonneg _
  nlinarith

/-- **命题 F 的纤维核心**：`∑_s η_s = m`、`η_s ∈ {0} ∪ [1,∞)` ⟹
`(∑_s √η_s)² ≤ min(m, |S|) · m`。两条上界（Cauchy–Schwarz 给 `|S|·m`，
`√η ≤ η` 给 `m²`）取小。 -/
theorem fiber_cauchy_bound {S : Type*} [Fintype S] (η : S → ℝ) (hη : ∀ s, 0 ≤ η s)
    {m : ℝ} (hsum : ∑ s, η s = m) (hint : ∀ s, η s = 0 ∨ 1 ≤ η s) :
    (∑ s, Real.sqrt (η s)) ^ 2 ≤ min m (Fintype.card S : ℝ) * m := by
  have h1 : (∑ s, Real.sqrt (η s)) ^ 2 ≤ (Fintype.card S : ℝ) * m := by
    have h := sqrt_sum_sq_le_card_mul η hη
    rwa [hsum] at h
  have h2 : (∑ s, Real.sqrt (η s)) ^ 2 ≤ m ^ 2 := by
    have h := sqrt_sum_sq_le_sq_sum η hη hint
    rwa [hsum] at h
  have hm : 0 ≤ m := hsum ▸ Finset.sum_nonneg fun s _ => hη s
  have hc : (0 : ℝ) ≤ (Fintype.card S : ℝ) := by positivity
  rcases le_total m (Fintype.card S : ℝ) with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- **装配（标量层）**：若 `P = (Q²m)⁻¹ ∑_x F_x` 且每个 `F_x ≤ min(m,Q)·m`、
`|X| = Q`，则 `P ≤ min(m,Q)/Q`。 -/
theorem propF_scalar {X : Type*} [Fintype X] {Q m : ℝ} (hQ : 0 < Q) (hm : 0 < m)
    (F : X → ℝ) (hF : ∀ x, F x ≤ min m Q * m)
    (hcard : (Fintype.card X : ℝ) = Q) (P : ℝ)
    (hP : P = (Q ^ 2 * m)⁻¹ * ∑ x, F x) :
    P ≤ min m Q / Q := by
  have hsum : ∑ x, F x ≤ Q * (min m Q * m) := by
    calc ∑ x, F x ≤ ∑ _x : X, min m Q * m := Finset.sum_le_sum fun x _ => hF x
      _ = (Fintype.card X : ℝ) * (min m Q * m) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = Q * (min m Q * m) := by rw [hcard]
  calc P = (Q ^ 2 * m)⁻¹ * ∑ x, F x := hP
    _ ≤ (Q ^ 2 * m)⁻¹ * (Q * (min m Q * m)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = min m Q / Q := by
        field_simp

/-- **命题 F 的公式层陈述**（Theorem 40′/40″ 的形状）：`η_{x,s}` 是 `x`-纤维的
权重表（非负整数、每行和 `= m`），`P` 是公式右端，则 `P ≤ min(m,Q)/Q`。 -/
theorem propF_formula_bound {X S : Type*} [Fintype X] [Fintype S]
    (η : X → S → ℝ) (hη : ∀ x s, 0 ≤ η x s) {m Q : ℝ} (hm : 0 < m) (hQ : 0 < Q)
    (hrow : ∀ x, ∑ s, η x s = m) (hint : ∀ x s, η x s = 0 ∨ 1 ≤ η x s)
    (hcard : (Fintype.card X : ℝ) = Q) (hcardS : (Fintype.card S : ℝ) = Q) (P : ℝ)
    (hP : P = (Q ^ 2 * m)⁻¹ * ∑ x, (∑ s, Real.sqrt (η x s)) ^ 2) :
    P ≤ min m Q / Q := by
  refine propF_scalar hQ hm (fun x => (∑ s, Real.sqrt (η x s)) ^ 2) (fun x => ?_)
    hcard P hP
  have h := fiber_cauchy_bound (η x) (hη x) (hrow x) (hint x)
  rwa [hcardS] at h

end PropF

end

end G13
