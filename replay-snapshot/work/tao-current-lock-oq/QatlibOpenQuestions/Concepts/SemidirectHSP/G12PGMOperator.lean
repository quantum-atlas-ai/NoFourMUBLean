/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# G12 · PGM 算子的矩阵级构造、41″/F 陈述化、R15-1、C–S 步（零 sorry）

对应任务：assess round 4 把「形式化侧」列为未给 A 的两大理由之一。本文件补齐四处：

1. **§1 PGM 算子的矩阵级构造**（补 `COVERAGE.md` 缺口 G6 的「谱分解」一半）：
   以**谱分解数据** `SpecData S = (U, d, UᴴU = 1, d ≥ 0, S = U·diag d·Uᴴ)` 为输入，
   - 定义 `root := U·diag((√d)⁻¹)·Uᴴ`（= `S^{-1/2}`，零空间上取 0）；
   - **证** `rootᴴ = root`、`root·S·root = P_supp`（`P_supp := U·diag(if d=0 then 0 else 1)·Uᴴ`）；
   - **构造** `G4Interface.PGMRoot S`（两条广义逆方程**证**出来，不是假设）；
   - 对态族 `{ρ_d}`：`0 ≤ E_d`、`∑_d E_d = P_supp`（POVM 完备性，`S = ∑_d ρ_d`）。

2. **§2 Theorem 41″ / 命题 F 的陈述化**：显式量词的 `Prop` + YKL 充分性接口。

3. **§3 R15-1 的形式化**：经典可逆门电路 = 置换列表；`eval` 是置换、逐门迭代、门数 = 长度。

4. **§4 Cauchy–Schwarz 步**：补 `G11.peak_le` 缺的第一式（Gram 界）。

**诚实分级**：§1、§3、§4 为 Lean 定理（零 sorry）；§2 为陈述层 + 已证胶水。
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import QatlibOpenQuestions.Concepts.SemidirectHSP.G4Interface
public import QatlibOpenQuestions.Concepts.SemidirectHSP.G11CoherentDLP
public import QatlibOpenQuestions.Concepts.SemidirectHSP.G1N6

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
open G1R1 G1T40
open scoped ComplexOrder MatrixOrder

namespace G12

noncomputable section

variable {n : Type*} [_finiteN : Fintype n] [_decidableN : DecidableEq n]
variable {S : Matrix n n ℂ}

/-! ## 1. PGM 算子：矩阵级构造

### 1.1 平均态 `Σ`（Hermitian / PSD）

`Σ := (1/|D|) • ∑_d ρ_d`。先对**未归一化和** `∑_d ρ_d` 证 Hermitian/PSD，
再乘非负实标量得归一化版的同一性质。
-/

section State

variable {ι : Type*} [_finiteIndex : Fintype ι]

/-- 未归一化的态和 `∑_d ρ_d`（PGM 的 `S`；`G4Interface.PGMRoot` 的约定）。 -/
def totalState (ρ : ι → Matrix n n ℂ) : Matrix n n ℂ := ∑ d, ρ d

/-- 归一化平均态 `Σ = (1/|D|) • ∑_d ρ_d`（草稿 §3.2 的 `Σ_t`）。 -/
def avgState (ρ : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  ((Fintype.card ι : ℝ))⁻¹ • ∑ d, ρ d

theorem avgState_eq_smul (ρ : ι → Matrix n n ℂ) :
    avgState ρ = ((Fintype.card ι : ℝ))⁻¹ • totalState ρ := rfl

/-- 有限和的 Hermitian 性。 -/
theorem isHermitian_sum {s : Finset ι} {f : ι → Matrix n n ℂ}
    (h : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi

/-- 有限和的半正定性。 -/
theorem posSemidef_sum {s : Finset ι} {f : ι → Matrix n n ℂ}
    (h : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **`Σ` 的 Hermitian 性**（由 `ρ_d` 的 Hermitian 性）。 -/
theorem totalState_isHermitian {ρ : ι → Matrix n n ℂ}
    (hρ : ∀ d, (ρ d).IsHermitian) : (totalState ρ).IsHermitian :=
  isHermitian_sum (fun d _ => hρ d)

/-- **`Σ` 的 PSD 性**（由 `ρ_d` 的 PSD 性）。 -/
theorem totalState_posSemidef {ρ : ι → Matrix n n ℂ}
    (hρ : ∀ d, (ρ d).PosSemidef) : (totalState ρ).PosSemidef :=
  posSemidef_sum (fun d _ => hρ d)

theorem avgState_isHermitian {ρ : ι → Matrix n n ℂ}
    (hρ : ∀ d, (ρ d).IsHermitian) : (avgState ρ).IsHermitian := by
  have hT : (∑ d, ρ d).IsHermitian := isHermitian_sum (fun d _ => hρ d)
  rw [Matrix.IsHermitian, avgState, Matrix.conjTranspose_smul, hT]
  simp

theorem avgState_posSemidef {ρ : ι → Matrix n n ℂ}
    (hρ : ∀ d, (ρ d).PosSemidef) : (avgState ρ).PosSemidef := by
  have hc : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
  have h := (totalState_posSemidef (n := n) hρ).smul (α := ℝ) hc
  simpa [avgState, totalState] using h

end State

/-! ### 1.2 谱分解数据与 `S^{-1/2}` -/

section Spectral

/-- **谱分解数据**：`UᴴU = 1`、`d ≥ 0`、`S = U·diag d·Uᴴ`。 -/
structure SpecData (S : Matrix n n ℂ) where
  /-- 酉矩阵（特征向量基）。 -/
  U : Matrix n n ℂ
  /-- 实特征值。 -/
  d : n → ℝ
  /-- 酉性 `Uᴴ * U = 1`。 -/
  unitary : Uᴴ * U = 1
  /-- 特征值非负（PSD）。 -/
  nonneg : ∀ i, 0 ≤ d i
  /-- 对角化 `S = U · diag(d) · Uᴴ`。 -/
  spec : S = U * diagonal (fun i => (d i : ℂ)) * Uᴴ

/-- 逆平方根的对角元 `(√d)⁻¹`（`d = 0` 时 `(0:ℝ)⁻¹ = 0`）。 -/
def rootDiag (d : n → ℝ) (i : n) : ℂ := (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ)

/-- 支撑指示子的对角元。 -/
def lamDiag (d : n → ℝ) (i : n) : ℂ := if d i = 0 then 0 else 1

/-- **`S^{-1/2}`**（矩阵级定义）。 -/
def root (D : SpecData S) : Matrix n n ℂ :=
  D.U * diagonal (rootDiag D.d) * D.Uᴴ

/-- **支撑投影** `P_supp`。 -/
def supportProj (D : SpecData S) : Matrix n n ℂ :=
  D.U * diagonal (lamDiag D.d) * D.Uᴴ

/-- 三明治乘法：`(U A Uᴴ)(U B Uᴴ) = U (AB) Uᴴ`（用 `UᴴU = 1`）。 -/
theorem diagonal_congr {f g : n → ℂ} (h : ∀ i, f i = g i) :
    diagonal f = diagonal g := by
  ext i j
  simp [Matrix.diagonal_apply, h]

theorem sandwich_mul {U A B : Matrix n n ℂ} (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
  calc (U * A * Uᴴ) * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ := by noncomm_ring
    _ = U * (A * B) * Uᴴ := by rw [hU]; noncomm_ring

/-- 三因子版。 -/
theorem sandwich_mul3 {U A B C : Matrix n n ℂ} (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ) * (U * B * Uᴴ) * (U * C * Uᴴ) = U * (A * B * C) * Uᴴ := by
  rw [sandwich_mul hU, sandwich_mul hU]

/-- 实对角矩阵自伴。 -/
theorem diagonal_selfAdjoint (d : n → ℝ) :
    (diagonal (fun i => (d i : ℂ)))ᴴ = diagonal (fun i => (d i : ℂ)) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp

/-- `(√d)⁻¹` 对角矩阵自伴。 -/
theorem diagonal_rootDiag_selfAdjoint (d : n → ℝ) :
    (diagonal (rootDiag d))ᴴ = diagonal (rootDiag d) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp [rootDiag]

/-- **`root` 是 Hermitian 的**。 -/
theorem root_isHermitian (D : SpecData S) : (root D).IsHermitian := by
  rw [Matrix.IsHermitian, root, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, diagonal_rootDiag_selfAdjoint, Matrix.mul_assoc]

/-- **标量核心**：`(√d)⁻¹ · d · (√d)⁻¹ = [d ≠ 0]`（`d ≥ 0`）。 -/
theorem rootDiag_key {d : ℝ} (hd : 0 ≤ d) :
    (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (d : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ)
      = if d = 0 then 0 else 1 := by
  by_cases h : d = 0
  · simp [h]
  · have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
    have hs : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hreal : (Real.sqrt d)⁻¹ * d * (Real.sqrt d)⁻¹ = 1 := by
      field_simp
      nlinarith [Real.sq_sqrt hd]
    have hcast : (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (d : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ)
        = ((1 : ℝ) : ℂ) := by
      have := congrArg ((↑) : ℝ → ℂ) hreal
      push_cast at this ⊢
      exact this
    simpa [h] using hcast

/-- `(√d)⁻¹·(√d)⁻¹ = (d:ℂ)⁻¹`（`d > 0`）。 -/
theorem rootDiag_sq {d : ℝ} (hpos : 0 < d) :
    (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = ((d : ℂ))⁻¹ := by
  have hreal : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = d⁻¹ := by
    rw [← mul_inv]
    congr 1
    nlinarith [Real.sq_sqrt (le_of_lt hpos)]
  have := congrArg ((↑) : ℝ → ℂ) hreal
  push_cast at this
  simpa using this

/-- **主恒等式**：`S^{-1/2} · S · S^{-1/2} = P_supp`。 -/
theorem root_mul_state_mul_root (D : SpecData S) :
    root D * S * root D = supportProj D := by
  calc root D * S * root D
      = (D.U * diagonal (rootDiag D.d) * D.Uᴴ)
          * (D.U * diagonal (fun i => (D.d i : ℂ)) * D.Uᴴ)
          * (D.U * diagonal (rootDiag D.d) * D.Uᴴ) := by simp only [root, D.spec]
    _ = D.U * (diagonal (rootDiag D.d) * diagonal (fun i => (D.d i : ℂ))
          * diagonal (rootDiag D.d)) * D.Uᴴ := sandwich_mul3 D.unitary
    _ = supportProj D := by
        rw [supportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        rw [show diagonal (fun i => rootDiag D.d i * ↑(D.d i) * rootDiag D.d i)
              = diagonal (lamDiag D.d) from
            diagonal_congr fun i => by
              simp only [lamDiag]
              exact rootDiag_key (D.nonneg i)]

/-! ### 1.3 `PGMRoot` 的构造（关闭 `G4Interface` 的接口假设） -/

/-- `root²` 的对角元：`invDiag d i = [d ≠ 0]·d⁻¹`。 -/
def invDiag (d : n → ℝ) (i : n) : ℂ := if d i = 0 then 0 else ((d i : ℂ))⁻¹

theorem rootDiag_mul_self {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (i : n) :
    rootDiag d i * rootDiag d i = invDiag d i := by
  by_cases h : d i = 0
  · simp [rootDiag, invDiag, h]
  · simp only [rootDiag, invDiag, h, if_false]
    exact rootDiag_sq (lt_of_le_of_ne (hd i) (Ne.symm h))

theorem invDiag_key_left {d : ℝ} (hd : 0 ≤ d) :
    (d : ℂ) * (if d = 0 then 0 else ((d : ℂ))⁻¹) * (d : ℂ) = (d : ℂ) := by
  by_cases h : d = 0
  · simp [h]
  · have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
    have hne : (d : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
    simp only [h, if_false]
    field_simp

theorem invDiag_key_right {d : ℝ} (hd : 0 ≤ d) :
    (if d = 0 then 0 else ((d : ℂ))⁻¹) * (d : ℂ) * (if d = 0 then 0 else ((d : ℂ))⁻¹)
      = (if d = 0 then 0 else ((d : ℂ))⁻¹) := by
  by_cases h : d = 0
  · simp [h]
  · have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
    have hne : (d : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
    simp only [h, if_false]
    field_simp

/-- `root * root = U · diag(invDiag d) · Uᴴ`。 -/
theorem root_mul_root (D : SpecData S) :
    root D * root D = D.U * diagonal (invDiag D.d) * D.Uᴴ := by
  rw [root, sandwich_mul D.unitary, Matrix.diagonal_mul_diagonal]
  rw [show diagonal (fun i => rootDiag D.d i * rootDiag D.d i) = diagonal (invDiag D.d) from
    diagonal_congr fun i => rootDiag_mul_self D.nonneg i]

/-- **由谱数据构造 `PGMRoot`**：两条广义逆方程都是**证**出来的。 -/
def toPGMRoot (D : SpecData S) : G4Interface.PGMRoot S where
  root := root D
  herm := root_isHermitian D
  ginv_left := by
    calc S * (root D * root D) * S
        = (D.U * diagonal (fun i => (D.d i : ℂ)) * D.Uᴴ)
            * (D.U * diagonal (invDiag D.d) * D.Uᴴ)
            * (D.U * diagonal (fun i => (D.d i : ℂ)) * D.Uᴴ) := by
          simp only [root_mul_root, D.spec]
      _ = D.U * (diagonal (fun i => (D.d i : ℂ)) * diagonal (invDiag D.d)
            * diagonal (fun i => (D.d i : ℂ))) * D.Uᴴ := sandwich_mul3 D.unitary
      _ = D.U * diagonal (fun i => (D.d i : ℂ)) * D.Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          rw [show diagonal (fun i => ↑(D.d i) * invDiag D.d i * ↑(D.d i))
                = diagonal (fun i => (D.d i : ℂ)) from
              diagonal_congr fun i => invDiag_key_left (D.nonneg i)]
      _ = S := D.spec.symm
  ginv_right := by
    calc (root D * root D) * S * (root D * root D)
        = (D.U * diagonal (invDiag D.d) * D.Uᴴ)
            * (D.U * diagonal (fun i => (D.d i : ℂ)) * D.Uᴴ)
            * (D.U * diagonal (invDiag D.d) * D.Uᴴ) := by
          simp only [root_mul_root, D.spec]
      _ = D.U * (diagonal (invDiag D.d) * diagonal (fun i => (D.d i : ℂ))
            * diagonal (invDiag D.d)) * D.Uᴴ := sandwich_mul3 D.unitary
      _ = D.U * diagonal (invDiag D.d) * D.Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          rw [show diagonal (fun i => invDiag D.d i * ↑(D.d i) * invDiag D.d i)
                = diagonal (invDiag D.d) from
              diagonal_congr fun i => invDiag_key_right (D.nonneg i)]
      _ = root D * root D := (root_mul_root D).symm

/-! ### 1.4 效果算子 `E_d`：PSD 与 POVM 完备性 -/

/-- **PGM 效果算子** `E_d = Σ^{-1/2} ρ_d Σ^{-1/2}`（矩阵级）。 -/
def pgmEffect (D : SpecData S) (ρd : Matrix n n ℂ) : Matrix n n ℂ :=
  root D * ρd * root D

/-- **`0 ≤ E_d`**：`root` Hermitian + `ρ_d ⪰ 0` ⟹ `E_d ⪰ 0`。 -/
theorem pgmEffect_posSemidef (D : SpecData S) {ρd : Matrix n n ℂ}
    (h : ρd.PosSemidef) : (pgmEffect D ρd).PosSemidef := by
  have hr : (root D)ᴴ = root D := root_isHermitian D
  have h' := h.mul_mul_conjTranspose_same (root D)
  simpa [pgmEffect, hr] using h'

theorem pgmEffect_isHermitian (D : SpecData S) {ρd : Matrix n n ℂ}
    (h : ρd.IsHermitian) : (pgmEffect D ρd).IsHermitian := by
  rw [Matrix.IsHermitian, pgmEffect, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    root_isHermitian D, h, Matrix.mul_assoc]

/-- **POVM 完备性**：`∑_d E_d = P_supp`（`S = ∑_d ρ_d`，未归一化约定）。 -/
theorem sum_pgmEffect_eq_supportProj (D : SpecData S) {ι : Type*} [Fintype ι]
    (ρ : ι → Matrix n n ℂ) (hS : ∑ d, ρ d = S) :
    ∑ d, pgmEffect D (ρ d) = supportProj D := by
  have hmove : (∑ d, pgmEffect D (ρ d)) = root D * (∑ d, ρ d) * root D := by
    simp only [pgmEffect, Finset.mul_sum, Finset.sum_mul]
  rw [hmove, hS, root_mul_state_mul_root]

end Spectral

/-! ## 2. Theorem 41″ / 命题 F 的陈述化 + YKL 充分性接口

本节把草稿 §4.2/§4.3 的「PGM 最优」与「任意测量上界」写成**带显式量词**的 `Prop`，
并把 YKL 充分性作为**接口**接上 `G4Interface` / `G1N6`。
诚实标注：YKL 算子条件（`YKLCondition`）与「`tr(AB) ≥ 0`（`A,B ⪰ 0`）」是
**陈述/标准引理**；本节证明的是它们与「最优性」之间的**逻辑胶水**，不是 YKL 本身。
-/
section Statements

variable {ι : Type*} [Fintype ι] [_decidableIndex : DecidableEq ι]

open G4Interface in
/-- **平均成功率**（Born 规则，复用 `G4Interface` 的定义）：
`(1/|ι|)·∑_d Re tr(E_d ρ_d)`。 -/
def avgSucc (E ρ : ι → Matrix n n ℂ) : ℝ := G4Interface.succProbOf E ρ

/-- **PGM 是最优测量**（显式量词版）：对**一切** POVM `{N_d}`，其成功率不超过 PGM 的。 -/
def PGMIsOptimal (D : SpecData S) (σ : ι → Matrix n n ℂ) : Prop :=
  ∀ N : ι → Matrix n n ℂ, (∀ d, (N d).PosSemidef) →
    (0 ≤ 1 - ∑ d, N d) →
    avgSucc N σ ≤ avgSucc (pgmEffect D ∘ σ) σ

/-- **PGM 恰好达到公式值 `P₀`** 且**最优**：Theorem 41″ 的结论形态。 -/
def PGMFormulaOptimal (D : SpecData S) (σ : ι → Matrix n n ℂ) (P₀ : ℝ) : Prop :=
  avgSucc (pgmEffect D ∘ σ) σ = P₀ ∧ PGMIsOptimal D σ

/-- **任一测量的上界**（命题 F 的形态）：`P ≤ K/Q` 对一切 POVM。 -/
def AnyMeasurementBound (σ : ι → Matrix n n ℂ) (K Q : ℝ) : Prop :=
  ∀ N : ι → Matrix n n ℂ, (∀ d, (N d).PosSemidef) → (0 ≤ 1 - ∑ d, N d) →
    avgSucc N σ ≤ K / Q

/-- **胶水 1（已证）**：若 PGM 的成功率恰为 `P₀`，则「PGM 最优」等价于
「一切 POVM 的成功率 ≤ `P₀`」——这是 Theorem 41″ 的标准改写。 -/
theorem pgmOptimal_iff_forall_le_formula (D : SpecData S) (σ : ι → Matrix n n ℂ) {P₀ : ℝ}
    (hP : avgSucc (pgmEffect D ∘ σ) σ = P₀) :
    PGMIsOptimal D σ ↔
      ∀ N : ι → Matrix n n ℂ, (∀ d, (N d).PosSemidef) → (0 ≤ 1 - ∑ d, N d) →
        avgSucc N σ ≤ P₀ := by
  constructor
  · intro h N hN hcompl
    rw [← hP]
    exact h N hN hcompl
  · intro h N hN hcompl
    rw [hP]
    exact h N hN hcompl

/-- **胶水 2（已证）**：命题 F 的界对**最优**测量也成立（若对一切测量成立）。
`hE`/`hcompl` 是 POVM 的两条公理（PSD + 完备性）；`G4Interface` 已对抽象接口
证明 `∑E_d` 是投影（故 `1 - ∑E_d ⪰ 0`），此处作为前提传入以保持本节纯陈述层。 -/
theorem optimal_le_of_any_bound (D : SpecData S) (σ : ι → Matrix n n ℂ) {K Q : ℝ}
    (h : AnyMeasurementBound σ K Q)
    (hE : ∀ d : ι, (pgmEffect D (σ d)).PosSemidef)
    (hcompl : (0 : Matrix n n ℂ) ≤ (1 : Matrix n n ℂ) - ∑ d : ι, pgmEffect D (σ d)) :
    avgSucc (pgmEffect D ∘ σ) σ ≤ K / Q :=
  h (pgmEffect D ∘ σ) hE hcompl

/-! ### 2.2 YKL 充分性接口 -/

/-- **YKL 算子条件**：`Y := ∑_d p_d M_d ρ_d M_d ⪰ p_j ρ_j`（∀ j）。 -/
def YKLCondition (p : ι → ℝ) (ρ M : ι → Matrix n n ℂ) : Prop :=
  ∀ j, (∑ i, ((p i : ℝ) : ℂ) • (M i * ρ i * M i) - ((p j : ℝ) : ℂ) • ρ j).PosSemidef

/-- **YKL 充分性（陈述，非本文件所证）**：若 `{M_d}` 是 POVM 且满足 YKL 算子条件，
则它在区分 `{ρ_d}`（先验 `p`）时最优。

实质内容（矩阵序 ⟹ 迹泛函比较，即 `tr(AB) ≥ 0` 对 `A,B ⪰ 0`）**未形式化**；
本文件只把它当作具名假设传入，并证它与最优性的逻辑胶水（`optimalityCriterion_of_ykl`）。 -/
def YKLSufficiency (ι : Type*) [Fintype ι] [_decidableIndex : DecidableEq ι] : Prop :=
  ∀ (p : ι → ℝ) (ρ M : ι → Matrix n n ℂ),
    (∀ d, (M d).PosSemidef) → (0 ≤ 1 - ∑ d, M d) →
    YKLCondition p ρ M → ∀ N : ι → Matrix n n ℂ, (∀ d, (N d).PosSemidef) →
      (0 ≤ 1 - ∑ d, N d) → avgSucc N ρ ≤ avgSucc M ρ

/-- **最优性判据接口**：把「PGM 满足 YKL 条件」与「PGM 最优」打包。
这是 Theorem 41″ 在矩阵层的最小接口：`ykl` 是可检验的算子不等式，`optimal` 是结论。 -/
structure OptimalityCriterion (D : SpecData S) (σ : ι → Matrix n n ℂ) : Prop where
  /-- PGM 效果算子满足 YKL 算子条件（均匀先验 `p ≡ 1`）。 -/
  ykl : YKLCondition (fun _ => 1) σ (pgmEffect D ∘ σ)
  /-- 由 YKL 充分性得到的结论。 -/
  optimal : PGMIsOptimal D σ

/-- **接上 YKL**：`YKLSufficiency` + PGM 的 YKL 条件 ⟹ `OptimalityCriterion`。 -/
theorem optimalityCriterion_of_ykl (D : SpecData S) (σ : ι → Matrix n n ℂ)
    (hE : ∀ d : ι, (pgmEffect D (σ d)).PosSemidef)
    (hcompl : (0 : Matrix n n ℂ) ≤ (1 : Matrix n n ℂ) - ∑ d : ι, pgmEffect D (σ d))
    (hYKL : YKLSufficiency (n := n) ι)
    (hykl : YKLCondition (fun _ => 1) σ (pgmEffect D ∘ σ)) :
    OptimalityCriterion (n := n) (S := S) (ι := ι) D σ where
  ykl := hykl
  optimal := hYKL (fun _ => 1) σ (pgmEffect D ∘ σ) hE hcompl hykl

end Statements

/-! ## 2.3 Theorem 41″ / 命题 F 在 `G1N6` 层上的陈述

把草稿 §4.2/§4.3 的两条主张写成**显式量词**的 `Prop`，并证明无条件版蕴含域内版。 -/
section N6Statements

/-- **定理 41″（无条件陈述）**：对任意 `k`、`m`（任意密度 ν），存在 POVM 达到
`psuccFormulaK` 且支配一切 POVM。相对 `G1N6.Theorem41_statement` 去掉了
`OptimalityDomain`（`m^k ≤ (q₁q₂)²`）假设（R11 升级）。 -/
def Theorem41_uncond_statement {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : G1T40.Bichar q1) (c2 : G1T40.Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (k : ℕ) : Prop :=
  ∃ M : POVM (ZMod q1 × ZMod q2) (G1N6.N6Idx q1 q2 m k),
    succProb (ZMod q1 × ZMod q2) (G1N6.N6Idx q1 q2 m k) M
        (fun d => G1N6.rhoStateK c1 c2 M1 M2 k d) = G1N6.psuccFormulaK M1 M2 k ∧
      ∀ M' : POVM (ZMod q1 × ZMod q2) (G1N6.N6Idx q1 q2 m k),
        succProb (ZMod q1 × ZMod q2) (G1N6.N6Idx q1 q2 m k) M'
            (fun d => G1N6.rhoStateK c1 c2 M1 M2 k d)
          ≤ succProb (ZMod q1 × ZMod q2) (G1N6.N6Idx q1 q2 m k) M
              (fun d => G1N6.rhoStateK c1 c2 M1 M2 k d)

/-- **无条件版蕴含域内版**（已证，纯量词弱化）。 -/
theorem theorem41_uncond_implies_domain {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2]
    (c1 : G1T40.Bichar q1) (c2 : G1T40.Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hdom : G1N6.OptimalityDomain q1 q2 m k) :
    Theorem41_uncond_statement c1 c2 M1 M2 k →
      G1N6.Theorem41_statement c1 c2 M1 M2 k hdom := by
  rintro ⟨M, h1, h2⟩
  exact ⟨M, h1, h2⟩

/-- **命题 F（陈述）**：**任意**测量（含最优）的联合成功率
`P ≤ min(m^k, q₁q₂)/q₁q₂`。 -/
def PropF_statement {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : G1T40.Bichar q1) (c2 : G1T40.Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (k : ℕ) : Prop :=
  ∀ M : POVM (ZMod q1 × ZMod q2) (G1N6.N6Idx q1 q2 m k),
    succProb (ZMod q1 × ZMod q2) (G1N6.N6Idx q1 q2 m k) M
        (fun d => G1N6.rhoStateK c1 c2 M1 M2 k d)
      ≤ min (((m : ℝ) ^ k)) (((q1 * q2 : ℕ) : ℝ)) / (((q1 * q2 : ℕ) : ℝ))

/-- **命题 F 蕴含「对最优测量成立」**（已证胶水）：把 `PropF_statement` 用到一个
达到公式值的 POVM 上，就得到 `P₀ ≤ min(m^k,Q)/Q`。 -/
theorem propF_at_optimal {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2]
    (c1 : G1T40.Bichar q1) (c2 : G1T40.Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hF : PropF_statement c1 c2 M1 M2 k)
    (M : POVM (ZMod q1 × ZMod q2) (G1N6.N6Idx q1 q2 m k)) :
    succProb (ZMod q1 × ZMod q2) (G1N6.N6Idx q1 q2 m k) M
        (fun d => G1N6.rhoStateK c1 c2 M1 M2 k d)
      ≤ min (((m : ℝ) ^ k)) (((q1 * q2 : ℕ) : ℝ)) / (((q1 * q2 : ℕ) : ℝ)) :=
  hF M

end N6Statements

/-! ## 3. R15-1：经典可逆门电路 = 置换列表

`routes/R15-coherent-uncompute.md` §3.1 的定理：无垃圾可逆的 `r`-反算电路
在计算基上是**置换**，可经典 poly 时间模拟。本节形式化其**组合/语义内核**：

* 电路 = 置换列表；`eval` = 逐门迭代（`foldr`）；
* `eval` 保持单射/双射（置换性）；
* **逆电路存在且门数相同**（= Bennett 的 uncompute 在组合层的正确性）；
* 「poly 门 ⟹ poly 时间求值」：形式化为「`eval c x` 恰需 `|c|` 步门作用」
  （`eval` 的定义即给出这个有限步计算过程）；**复杂度类的部分不形式化**
  （Mathlib 无复杂度语义），此处只给元级注释。
-/

section R15

variable {w : ℕ}

/-- 宽度 `w` 的计算基态集合（以 `Fin (2^w)` 编号）。 -/
abbrev Reg (w : ℕ) := Fin (2 ^ w)

/-- 经典门：基态上的函数（可逆门 = 置换）。 -/
abbrev Gate (w : ℕ) := Reg w → Reg w

/-- 经典（可逆）门电路：门表，表首先作用。 -/
abbrev Circuit (w : ℕ) := List (Gate w)

/-- 电路语义：**逐门迭代**求值。 -/
def eval (c : Circuit w) : Reg w → Reg w := c.foldr (fun g f => g ∘ f) id

/-- 门数 = 表长。 -/
def gateCount (c : Circuit w) : ℕ := c.length

theorem gateCount_eq_length (c : Circuit w) : gateCount c = c.length := rfl

/-- 空电路 = 恒等。 -/
theorem eval_nil : eval ([] : Circuit w) = id := rfl

/-- **一步一个门**：`eval (g :: c) x = g (eval c x)`（有限步求值的递归式）。 -/
theorem eval_cons_apply (g : Gate w) (c : Circuit w) (x : Reg w) :
    eval (g :: c) x = g (eval c x) := rfl

/-- 单门电路。 -/
theorem eval_singleton (g : Gate w) : eval [g] = g := rfl

/-- 串联：`eval (a ++ b) = eval a ∘ eval b`。 -/
theorem eval_append (a b : Circuit w) : eval (a ++ b) = eval a ∘ eval b := by
  induction a with
  | nil => simp [eval]
  | cons g t ih =>
      simp only [List.cons_append, eval, List.foldr_cons] at ih ⊢
      rw [ih, Function.comp_assoc]

/-- **`eval` 保持单射**（逐门单射 ⟹ 整体单射）。 -/
theorem eval_injective (c : Circuit w) (h : ∀ g ∈ c, Function.Injective g) :
    Function.Injective (eval c) := by
  induction c with
  | nil =>
      intro x y hxy
      change x = y at hxy
      exact hxy
  | cons g t ih =>
      intro x y hxy
      simp only [eval_cons_apply] at hxy
      have hg : Function.Injective g := h g (by simp)
      have ht : ∀ g' ∈ t, Function.Injective g' := fun g' hg' => h g' (by simp [hg'])
      exact ih ht (hg hxy)

/-- **`eval` 保持双射**（= R15-1 的「电路实现置换」）。 -/
theorem eval_bijective (c : Circuit w) (h : ∀ g ∈ c, Function.Bijective g) :
    Function.Bijective (eval c) := by
  have hinj : Function.Injective (eval c) := eval_injective c (fun g hg => (h g hg).1)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- **逆电路存在且门数相同**（Bennett uncompute 的组合层正确性）。 -/
theorem exists_inverse_circuit (c : Circuit w) (h : ∀ g ∈ c, Function.Bijective g) :
    ∃ c' : Circuit w, c'.length = c.length ∧ eval c' ∘ eval c = id := by
  induction c with
  | nil => exact ⟨[], rfl, by simp [eval]⟩
  | cons g t ih =>
      have ht : ∀ g' ∈ t, Function.Bijective g' := fun g' hg' => h g' (by simp [hg'])
      obtain ⟨t', hlen, htinv⟩ := ih ht
      refine ⟨t' ++ [Function.invFun g], by simp [hlen], ?_⟩
      have hg : Function.Bijective g := h g (by simp)
      have hgg : ∀ y, Function.invFun g (g y) = y :=
        fun y => Function.leftInverse_invFun hg.injective y
      have h2 : eval (t' ++ [Function.invFun g]) = eval t' ∘ Function.invFun g := by
        rw [eval_append, eval_singleton]
      rw [h2]
      funext x
      simp only [Function.comp_apply]
      rw [eval_cons_apply, hgg]
      exact congrFun htinv x

/-- **R15-1（有限步求值内核，显式陈述）**：若 `P = eval c` 且 `c` 的每个门是置换，
则 `P` 是置换，且 `P`（以及 `P⁻¹`）都可**逐门求值**：`|c|` 步、每步一次门作用。
「poly 时间」= `|c| = poly(w)` 时的元级结论（复杂度类不形式化）。 -/
theorem r15_1_core (c : Circuit w) (h : ∀ g ∈ c, Function.Bijective g) :
    Function.Bijective (eval c) ∧
      (∃ c' : Circuit w, c'.length = c.length ∧ eval c' ∘ eval c = id) :=
  ⟨eval_bijective c h, exists_inverse_circuit c h⟩

end R15

/-! ## 4. Cauchy–Schwarz 步：补 `G11.peak_le` 缺的第一式

R15 §3.2 的完整链：`P(peak) = (1/(pQ))∑_{u,u'} c_u c̄_{u'}⟨χ_{u'}|χ_u⟩
≤ (Σ_u√s_u)²/(pQ) ≤ p/Q`。`G11.peak_le` 只给了**第二式**（`(Σ√s)²/(pQ) ≤ p/Q`）。
本节补**第一式**：`|⟨χ_{u'}|χ_u⟩| ≤ √(s_u s_{u'})`（Cauchy–Schwarz，逐项）
⟹ 三角不等式 ⟹ Gram 界。
-/

section CauchySchwarz

/-- **Gram 界（第一式的抽象核）**：若 `‖c u‖ ≤ 1`、`‖g u v‖ ≤ √(s u)·√(s v)`，则
`‖∑_u ∑_v c_u c̄_v g u v‖ ≤ (∑_u √(s u))²`。

物理含义：`c_u` = 分支相位（`|c_u| = 1`，均匀先验已提出 `1/√p`），
`g u v = ⟨χ_v|χ_u⟩` 由 Cauchy–Schwarz 满足 `|g u v| ≤ √(s_u s_v)`。 -/
theorem gram_bound {p : ℕ} (c : Fin p → ℂ) (s : Fin p → ℝ) (g : Fin p → Fin p → ℂ)
    (hc : ∀ u, ‖c u‖ ≤ 1)
    (hg : ∀ u v, ‖g u v‖ ≤ Real.sqrt (s u) * Real.sqrt (s v)) :
    ‖∑ u, ∑ v, c u * (starRingEnd ℂ) (c v) * g u v‖
      ≤ (∑ u, Real.sqrt (s u)) ^ 2 := by
  have h1 : ‖∑ u, ∑ v, c u * (starRingEnd ℂ) (c v) * g u v‖
      ≤ ∑ u, ∑ v, Real.sqrt (s u) * Real.sqrt (s v) := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun u _ => ?_)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun v _ => ?_)
    calc ‖c u * (starRingEnd ℂ) (c v) * g u v‖
        = ‖c u‖ * ‖c v‖ * ‖g u v‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj]
      _ ≤ 1 * 1 * (Real.sqrt (s u) * Real.sqrt (s v)) := by
          have hu : ‖c u‖ ≤ 1 := hc u
          have hv : ‖c v‖ ≤ 1 := hc v
          have h1 : ‖c u‖ * ‖c v‖ ≤ 1 * 1 :=
            mul_le_mul hu hv (norm_nonneg _) (by norm_num)
          exact mul_le_mul h1 (hg u v) (norm_nonneg _) (by positivity)
      _ = Real.sqrt (s u) * Real.sqrt (s v) := by ring
  calc ‖∑ u, ∑ v, c u * (starRingEnd ℂ) (c v) * g u v‖
      ≤ ∑ u, ∑ v, Real.sqrt (s u) * Real.sqrt (s v) := h1
    _ = (∑ u, Real.sqrt (s u)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]

/-- **完整链**：`P ≤ (Σ√s)²/(pQ) ≤ p/Q`（第一式 + `G11.peak_le`）。 -/
theorem peak_le_full {p Q : ℕ} (hp : 0 < p) (hQ : 0 < Q) (s : Fin p → ℝ)
    (h0 : ∀ u, 0 ≤ s u) (h1 : ∀ u, s u ≤ 1) (c : Fin p → ℂ) (g : Fin p → Fin p → ℂ)
    (hc : ∀ u, ‖c u‖ ≤ 1)
    (hg : ∀ u v, ‖g u v‖ ≤ Real.sqrt (s u) * Real.sqrt (s v)) :
    ‖∑ u, ∑ v, c u * (starRingEnd ℂ) (c v) * g u v‖ / ((p : ℝ) * (Q : ℝ))
      ≤ (p : ℝ) / (Q : ℝ) := by
  have hpq : (0:ℝ) < (p : ℝ) * (Q : ℝ) := by
    have h1' : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp
    have h2' : (0:ℝ) < (Q:ℝ) := by exact_mod_cast hQ
    exact mul_pos h1' h2'
  have hstep : ‖∑ u, ∑ v, c u * (starRingEnd ℂ) (c v) * g u v‖ / ((p : ℝ) * (Q : ℝ))
      ≤ (∑ u, Real.sqrt (s u)) ^ 2 / ((p : ℝ) * (Q : ℝ)) :=
    div_le_div_of_nonneg_right (gram_bound c s g hc hg) (le_of_lt hpq)
  exact le_trans hstep (G11.peak_le hp hQ s h0 h1)

end CauchySchwarz

end

end G12
