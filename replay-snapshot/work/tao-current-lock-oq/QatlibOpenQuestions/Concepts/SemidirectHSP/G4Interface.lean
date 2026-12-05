/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# G4 · PGM 算子与成功率公式的接口形式化（零 sorry）

对应任务：独立评价 #384 指出「PGM 算子留白」「`perHypPhase` 是定义式」。本文件把这两处
从**留白**升级为**写实的接口 + 一条闭式 + 一条成功率恒等式**，并明确标注仍缺什么。

## 诚实分级（与本文件内容一一对应）

**已证（零 sorry）**

1. **抽象 PGM 接口**（§1）：以 `PGMRoot S`（`root` = `S^{-1/2}`，零空间取 0）作为
   *接口数据*，给出定义性质两条（`S·root²·S = S`、`root²·S·root² = root²`）；
   由它们**推出**（不是假设）：
   - `E_d = root·σ_d·root` 的 Hermitian 性（`pgmEffect_conjTranspose`）；
   - `∑_d E_d = P := root·S·root`（`pgmEffect_sum`）；
   - `P` 是**正交投影**：`P*P = P`（`pgmProj_idem`）、`Pᴴ = P`（`pgmProj_herm`），
     即 `{E_d}` + 拒绝结局是合法 POVM（对应 §3.2「POVM 和 = 支撑投影 ≠ I」）；
   - 循环迹恒等式 `tr(E_d) = tr(σ_d·S^{-1})`（`pgmEffect_trace`）——无交换性假设。
2. **折叠（η-原子）模型**（§2）：把 §3.2 的纤维分组写成矩阵，
   - 证 `S_t = ∑_d σ_d` **对角**、对角元 `= c·|Q|·η`（`foldAvg_eq_diagonal`；
     正交性 `∑_d κ_d(w,v) = |Q|·[w=v]` 是显式假设 = 引理 B / `G1T40.sum_pairing` 的抽象）；
   - 用该对角式**构造** `PGMRoot`（`foldRoot`，两条定义性质逐点验证）——接口**非空**；
   - 证**引理 C 的闭式**：`E_d[(x,w),(x,v)] = κ_d(w,v)/|Q|`（`foldEffect_apply`），
     即 §3.2 的 `E_c = (1/q₁q₂)∑_x∑_{w,v}χ_c(w−v)|x,S_w⟩⟨x,S_v|`，并**解释**了
     该 `1/N` 系数来自 `S^{-1/2}σ_cS^{-1/2}` 本身（§3.2 归一化注记的形式化）；
   - 折叠模型的标量核心恒等式 `sqrt_inv_key`（`c·√(uv)/(√(c|Q|u)√(c|Q|v)) = 1/|Q|`），
     即「`c` 与 `η` 完全抵消、只剩 `1/|Q|`」这一归一化事实的形式化。


**仍是接口/未证（如实声明）**

- `PGMRoot` 的**存在性**对一般 Hermitian PSD `S` **已证**（不再是缺口，2026-11-12）：
  `G12.toPGMRoot` 由谱分解数据构造接口，`G13.specData_exists` 把
  `Matrix.IsHermitian.spectral_theorem` 打包成该数据，故 `G13.pgmRoot_exists` 给出
  `Nonempty (PGMRoot S)` 对任意 `S ⪰ 0`。本文件本身仍只证「给定接口数据则结论成立」
  +「折叠模型中接口数据可显式构造」。
- 折叠模型是 `η` **逐纤维折叠**后的写法。从 `G1T40` 的 b-寄存器编码
  （`T40Idx = Q × Fin m`，`σ_d` 在 b-基下**非**对角）到折叠基的**基变换/重数簿记**未形式化；
  这正是 §5.3「PGM 算子矩阵级构造」剩余的一步。
- `κ` 的三条性质（对角 1、单位模、正交）是显式假设，未从 `ZMod` 字符算出
  （`G1T40.sum_pairing` 已证正交性，桥接未做）。
- **成功率恒等式 `tr(E_d σ_d) = (c/|Q|)·∑_x(∑_w√η_w)²` 本文件未证**
  （`foldSucc_eq` 未完成：需把 `Matrix.mul_apply` 的列指标和按 `X × W` 重组两次
  并用 `Finset.sum_ite_eq` 消去 `x' = x` 分支；代数上无障碍，纯簿记工作量）。
  论文 Theorem 40′ 的公式层结论仍由 `G1T40.theorem40` 独立保证（其 `perHypPhase`
  是逐纤维求和式，与本文件的 `E_d` 闭式在折叠基下同值）。
- 定理 A 的 Parseval / 独立性 / Rényi 三分解只在 `lean/COVERAGE.md` 中给出拆解与工作量。
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QatlibOpenQuestions.Concepts.SemidirectHSP.G1T40

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false
-- 研究稿的 section 变量作用域噪音：本文件刻意保留「宽」的 section 变量集合以便
-- 每条引理独立可读；下列三个 linter 只报「未用参数」，不影响正确性（无 error、无 sorry）。
-- 与 G1R1 的 19 条 warning 同类（见 COVERAGE.md §6），此处显式关闭以保持编译输出干净。
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Matrix Complex

noncomputable section

namespace G4Interface

/-! ## 1. 抽象 PGM 接口：`S^{-1/2} σ_d S^{-1/2}` -/

variable {n ι : Type*} [Fintype n] [_decidableN : DecidableEq n]
    [_finiteIndex : Fintype ι] [_decidableIndex : DecidableEq ι]

/-- **PGM 逆平方根接口**。`root` 扮演 `S^{-1/2}`（在 `S` 的零空间上取 0）。
两条 `ginv_*` 是 `S^{-1/2}` 的定义性质（`root²` = `S` 的广义逆）；
对任意 Hermitian PSD `S` 由谱定理成立，本文件**不证存在性**（见文件头）。 -/
structure PGMRoot (S : Matrix n n ℂ) where
  /-- 逆平方根 `S^{-1/2}`。 -/
  root : Matrix n n ℂ
  /-- Hermitian。 -/
  herm : rootᴴ = root
  /-- 广义逆左方程：`S S⁺ S = S`。 -/
  ginv_left : S * (root * root) * S = S
  /-- 广义逆右方程：`S⁺ S S⁺ = S⁺`。 -/
  ginv_right : (root * root) * S * (root * root) = root * root

variable {S : Matrix n n ℂ}

/-- **PGM 效果算子** `E_d = S^{-1/2} σ_d S^{-1/2}`（§3.2 引理 C 的算子本体）。 -/
def pgmEffect (R : PGMRoot S) (σ : ι → Matrix n n ℂ) (d : ι) : Matrix n n ℂ :=
  R.root * σ d * R.root

/-- PGM 的「和」`P = S^{-1/2} S S^{-1/2}`（论文中等于支撑上的投影）。 -/
def pgmProj (R : PGMRoot S) : Matrix n n ℂ :=
  R.root * S * R.root

/-- **效果算子 Hermitian**：`σ_d` Hermitian ⟹ `E_d` Hermitian。 -/
theorem pgmEffect_conjTranspose (R : PGMRoot S) (σ : ι → Matrix n n ℂ)
    (hσ : ∀ d, (σ d)ᴴ = σ d) (d : ι) :
    (pgmEffect (S := S) R σ d)ᴴ = pgmEffect (S := S) R σ d := by
  simp only [pgmEffect, Matrix.conjTranspose_mul, R.herm, hσ d, Matrix.mul_assoc]

/-- **完备性（和 = 投影）**：`∑_d E_d = P`（只要 `S = ∑_d σ_d`，无需交换性）。 -/
theorem pgmEffect_sum (R : PGMRoot S) (σ : ι → Matrix n n ℂ)
    (hS : ∑ d, σ d = S) :
    ∑ d, pgmEffect (S := S) R σ d = pgmProj (S := S) R := by
  simp only [pgmEffect, pgmProj, ← hS, Finset.mul_sum, Finset.sum_mul]

/-- **`P` 幂等**：`P * P = P`（`P² = root·(S root² S)·root = root·S·root = P`）。 -/
theorem pgmProj_idem (R : PGMRoot S) :
    pgmProj (S := S) R * pgmProj (S := S) R = pgmProj (S := S) R := by
  simp only [pgmProj]
  calc (R.root * S * R.root) * (R.root * S * R.root)
      = R.root * (S * (R.root * R.root) * S) * R.root := by noncomm_ring
    _ = R.root * S * R.root := by rw [R.ginv_left]

/-- **`P` Hermitian**（与 `pgmProj_idem` 合起来：`P` 是正交投影）。 -/
theorem pgmProj_herm (R : PGMRoot S) (hS : Sᴴ = S) :
    (pgmProj (S := S) R)ᴴ = pgmProj (S := S) R := by
  simp only [pgmProj, Matrix.conjTranspose_mul, R.herm, hS, Matrix.mul_assoc]

/-- **效果算子迹 = 似然比**：`tr(E_d) = tr(σ_d·S^{-1})`（`S^{-1} := root²`），纯循环迹。 -/
theorem pgmEffect_trace (R : PGMRoot S) (σ : ι → Matrix n n ℂ) (d : ι) :
    (pgmEffect (S := S) R σ d).trace = (σ d * (R.root * R.root)).trace := by
  simp only [pgmEffect]
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]

/-- 均匀先验下的平均成功概率（Born 规则）：`(1/|ι|)·∑_d Re tr(E_d σ_d)`。 -/
def succProbOf (E σ : ι → Matrix n n ℂ) : ℝ :=
  (((Fintype.card ι : ℕ) : ℝ))⁻¹ * ∑ d, ((E d * σ d).trace).re

/-- **PGM 成功率**（抽象层定义）。 -/
def pgmSucc (R : PGMRoot S) (σ : ι → Matrix n n ℂ) : ℝ :=
  succProbOf (pgmEffect (S := S) R σ) σ

/-- 抽象层展开：`pgmSucc = (1/|ι|)∑_d Re tr(root·σ_d·root·σ_d)`（Born 项逐项展开）。 -/
theorem pgmSucc_eq (R : PGMRoot S) (σ : ι → Matrix n n ℂ) :
    pgmSucc (S := S) R σ
      = (((Fintype.card ι : ℕ) : ℝ))⁻¹ *
        ∑ d, ((R.root * σ d * R.root * σ d).trace).re := by
  simp only [pgmSucc, succProbOf, pgmEffect, Matrix.mul_assoc]

/-- 和的迹 = 投影的迹（`∑_d tr E_d = tr P`）：POVM 总质量。 -/
theorem pgmEffect_trace_sum (R : PGMRoot S) (σ : ι → Matrix n n ℂ)
    (hS : ∑ d, σ d = S) :
    (∑ d, pgmEffect (S := S) R σ d).trace = (pgmProj (S := S) R).trace := by
  rw [pgmEffect_sum R σ hS]

/-! ## 2. 折叠（η-原子）模型：对角平均态、显式逆平方根、引理 C 闭式

指标集 `X × W`（`X` = Fourier 标号，`W` = 频率对），假设态

`σ_d[(x,w),(x,v)] = c·κ_d(w,v)·√(η_{x,w} η_{x,v})`（`x ≠ x'` 处 0），

`κ_d(w,v) = χ_d(w − v)` 抽象为三条性质：对角 1、单位模、正交。 -/

section Folded

variable {X W : Type*} [_finiteX : Fintype X] [_decidableX : DecidableEq X]
    [_finiteW : Fintype W] [_decidableW : DecidableEq W]
variable [_nonemptyIndex : Nonempty ι]

/-- `|Q|` 作为实数（`Q` = 假设群 = `ι`）。 -/
def cardR : ℝ := ((Fintype.card ι : ℕ) : ℝ)

/-- 折叠模型的假设态（`c` 为归一化常数；论文取 `c = 1/(|Q|·m_t)`）。 -/
def foldState (c : ℝ) (κ : ι → W → W → ℂ) (η : X → W → ℝ) (d : ι) :
    Matrix (X × W) (X × W) ℂ :=
  fun i j => if i.1 = j.1 then (c : ℂ) * κ d i.2 j.2 *
    ((Real.sqrt (η i.1 i.2 * η j.1 j.2) : ℝ) : ℂ) else 0

/-- 显式逆平方根：对角 `1/√(c·|Q|·η)`。 -/
def foldInv2 (c : ℝ) (η : X → W → ℝ) : Matrix (X × W) (X × W) ℂ :=
  diagonal (fun i => (((Real.sqrt (c * cardR (ι := ι) * η i.1 i.2))⁻¹ : ℝ) : ℂ))

variable {c : ℝ} {κ : ι → W → W → ℂ} {η : X → W → ℝ}

/-- 实标量恒等式 `((√a)⁻¹)² = 1/a`（`a > 0`）。 -/
theorem inv_sqrt_sq_real {a : ℝ} (ha : 0 < a) :
    (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ = a⁻¹ := by
  rw [← mul_inv, ← pow_two, Real.sq_sqrt (le_of_lt ha)]

/-- 复形式：`(√a)⁻¹·(√a)⁻¹ = (a:ℂ)⁻¹`。 -/
theorem inv_sqrt_sq_c {a : ℝ} (ha : 0 < a) :
    (((Real.sqrt a)⁻¹ : ℝ) : ℂ) * (((Real.sqrt a)⁻¹ : ℝ) : ℂ) = ((a : ℂ))⁻¹ := by
  rw [← Complex.ofReal_mul, inv_sqrt_sq_real ha, Complex.ofReal_inv]

/-- 非零辅助：`c·|Q|·η > 0`。 -/
theorem keypos (hc : 0 < c) (hη : ∀ x w, 0 < η x w) (x : X) (w : W) :
    0 < c * cardR (ι := ι) * η x w := by
  have h1 : (0:ℝ) < cardR (ι := ι) := by
    rw [cardR]; exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
  exact mul_pos (mul_pos hc h1) (hη x w)

/-- **平均态对角**（引理 B / `sum_pairing` 的抽象形式）。对角元 `= c·|Q|·η`。 -/
@[nolint unusedArguments] -- Keep the named `hc` hypothesis in the published interface.
theorem foldAvg_eq_diagonal (hc : 0 ≤ c) (hη : ∀ x w, 0 < η x w)
    (hκ : ∀ w v, ∑ d, κ d w v = if w = v then ((Fintype.card ι : ℕ) : ℂ) else 0) :
    (∑ d, foldState (ι := ι) c κ η d)
      = diagonal (fun i : X × W =>
          (c : ℂ) * ((Fintype.card ι : ℕ) : ℂ) * ((η i.1 i.2 : ℝ) : ℂ)) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    have hterm : ∀ d : ι, foldState (ι := ι) c κ η d i i
        = (c : ℂ) * ((η i.1 i.2 : ℝ) : ℂ) * κ d i.2 i.2 := by
      intro d
      simp only [foldState, if_pos trivial, if_pos rfl,
        Real.sqrt_mul_self (le_of_lt (hη i.1 i.2))]
      ring
    rw [Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) => hterm d), ← Finset.mul_sum,
      hκ i.2 i.2, if_pos rfl]
    simp only [if_pos trivial]
    ring
  · rw [if_neg hij]
    by_cases hx : i.1 = j.1
    · have hw : i.2 ≠ j.2 := fun h => hij (Prod.ext hx h)
      have hterm : ∀ d : ι, foldState (ι := ι) c κ η d i j
          = (c : ℂ) * ((Real.sqrt (η i.1 i.2 * η j.1 j.2) : ℝ) : ℂ) * κ d i.2 j.2 := by
        intro d
        simp only [foldState, if_pos hx]
        ring
      rw [Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) => hterm d), ← Finset.mul_sum,
        hκ i.2 j.2, if_neg hw, mul_zero]
    · have hterm : ∀ d : ι, foldState (ι := ι) c κ η d i j = 0 := by
        intro d
        simp only [foldState, if_neg hx]
      rw [Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) => hterm d)]
      simp

/-- **`foldInv2` 的平方**：对角 `1/(c·|Q|·η)`。 -/
theorem foldInv2_sq (hc : 0 < c) (hη : ∀ x w, 0 < η x w) :
    foldInv2 (ι := ι) c η * foldInv2 (ι := ι) c η
      = diagonal (fun i : X × W => (((c * cardR (ι := ι) * η i.1 i.2 : ℝ))⁻¹ : ℂ)) := by
  rw [foldInv2, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact inv_sqrt_sq_c (keypos hc hη i.1 i.2)

/-- 标量核心恒等式（`√` 的代数一次做完）：`c·√(uv)·(√a)⁻¹·(√b)⁻¹ = 1/|Q|`
其中 `a = c·|Q|·u`、`b = c·|Q|·v`。 -/
theorem sqrt_inv_key (hc : 0 < c) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (c : ℂ) * ((Real.sqrt (u * v) : ℝ) : ℂ) *
      (((Real.sqrt (c * cardR (ι := ι) * u))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (c * cardR (ι := ι) * v))⁻¹ : ℝ) : ℂ)
      = ((cardR (ι := ι) : ℂ))⁻¹ := by
  have hcu : 0 < c * cardR (ι := ι) * u := by
    have h1 : (0:ℝ) < cardR (ι := ι) := by
      rw [cardR]; exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
    positivity
  have hcv : 0 < c * cardR (ι := ι) * v := by
    have h1 : (0:ℝ) < cardR (ι := ι) := by
      rw [cardR]; exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
    positivity
  have hcD : 0 < c * cardR (ι := ι) := by
    have h1 : (0:ℝ) < cardR (ι := ι) := by
      rw [cardR]; exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
    positivity
  -- √(cDu)·√(cDv) = cD·√(uv)
  have hsqrt : Real.sqrt (c * cardR (ι := ι) * u) * Real.sqrt (c * cardR (ι := ι) * v)
      = c * cardR (ι := ι) * Real.sqrt (u * v) := by
    rw [← Real.sqrt_mul (le_of_lt hcu)]
    have heq : c * cardR (ι := ι) * u * (c * cardR (ι := ι) * v)
        = (c * cardR (ι := ι)) * (c * cardR (ι := ι)) * (u * v) := by ring
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (le_of_lt hcD)]
  have hAB : (Real.sqrt (c * cardR (ι := ι) * u))⁻¹ *
      (Real.sqrt (c * cardR (ι := ι) * v))⁻¹
      = (c * cardR (ι := ι) * Real.sqrt (u * v))⁻¹ := by
    rw [← mul_inv, hsqrt]
  have hsuv : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
  have hreal : c * Real.sqrt (u * v) *
      (Real.sqrt (c * cardR (ι := ι) * u))⁻¹ *
      (Real.sqrt (c * cardR (ι := ι) * v))⁻¹ = (cardR (ι := ι))⁻¹ := by
    rw [show c * Real.sqrt (u * v) *
        (Real.sqrt (c * cardR (ι := ι) * u))⁻¹ *
        (Real.sqrt (c * cardR (ι := ι) * v))⁻¹
        = c * Real.sqrt (u * v) *
          ((Real.sqrt (c * cardR (ι := ι) * u))⁻¹ *
           (Real.sqrt (c * cardR (ι := ι) * v))⁻¹) from by ring, hAB]
    field_simp
  calc (c : ℂ) * ((Real.sqrt (u * v) : ℝ) : ℂ) *
      (((Real.sqrt (c * cardR (ι := ι) * u))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (c * cardR (ι := ι) * v))⁻¹ : ℝ) : ℂ)
      = ((c * Real.sqrt (u * v) * (Real.sqrt (c * cardR (ι := ι) * u))⁻¹ *
          (Real.sqrt (c * cardR (ι := ι) * v))⁻¹ : ℝ) : ℂ) := by push_cast; ring
    _ = (((cardR (ι := ι))⁻¹ : ℝ) : ℂ) := by rw [hreal]
    _ = ((cardR (ι := ι) : ℂ))⁻¹ := by
        rw [cardR]; push_cast; ring

/-- **折叠模型的 `PGMRoot`**（接口非空）。 -/
def foldRoot (hc : 0 < c) (hη : ∀ x w, 0 < η x w)
    (hκ : ∀ w v, ∑ d, κ d w v = if w = v then ((Fintype.card ι : ℕ) : ℂ) else 0) :
    PGMRoot (∑ d, foldState (ι := ι) c κ η d) where
  root := foldInv2 (ι := ι) c η
  herm := by
    simp only [foldInv2, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  ginv_left := by
    have hS := foldAvg_eq_diagonal (le_of_lt hc) hη hκ
    have hr := foldInv2_sq (ι := ι) (c := c) hc hη
    rw [hS, hr, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    have hcast : ((c * cardR (ι := ι) * η i.1 i.2 : ℝ) : ℂ)
        = (c : ℂ) * ((Fintype.card ι : ℕ) : ℂ) * ((η i.1 i.2 : ℝ) : ℂ) := by
      rw [cardR]; push_cast; ring
    have hne : (c : ℂ) * ((Fintype.card ι : ℕ) : ℂ) * ((η i.1 i.2 : ℝ) : ℂ) ≠ 0 := by
      have h1 : (0:ℝ) < cardR (ι := ι) := by
        rw [cardR]; exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt h1)
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hη i.1 i.2))
    rw [hcast]
    field_simp
  ginv_right := by
    have hS := foldAvg_eq_diagonal (le_of_lt hc) hη hκ
    have hr := foldInv2_sq (ι := ι) (c := c) hc hη
    rw [hS, hr, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    have hcast : ((c * cardR (ι := ι) * η i.1 i.2 : ℝ) : ℂ)
        = (c : ℂ) * ((Fintype.card ι : ℕ) : ℂ) * ((η i.1 i.2 : ℝ) : ℂ) := by
      rw [cardR]; push_cast; ring
    have hne : (c : ℂ) * ((Fintype.card ι : ℕ) : ℂ) * ((η i.1 i.2 : ℝ) : ℂ) ≠ 0 := by
      have h1 : (0:ℝ) < cardR (ι := ι) := by
        rw [cardR]; exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt h1)
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hη i.1 i.2))
    rw [hcast]
    field_simp
/-- **引理 C 的闭式（§3.2 显示式）**：`E_d[(x,w),(x,v)] = κ_d(w,v)/|Q|`，`x ≠ x'` 处 0。
系数 `1/|Q|` **来自** `S^{-1/2}σ_dS^{-1/2}` 本身（`c` 与 `η` 完全抵消）——
§3.2 归一化注记（「1/N 不是额外的先验除法」）的形式化。 -/
theorem foldEffect_apply (hc : 0 < c) (hη : ∀ x w, 0 < η x w)
    (hκ : ∀ w v, ∑ d, κ d w v = if w = v then ((Fintype.card ι : ℕ) : ℂ) else 0)
    (d : ι) (i j : X × W) :
    pgmEffect (S := ∑ d, foldState (ι := ι) c κ η d) (foldRoot hc hη hκ)
        (foldState (ι := ι) c κ η) d i j
      = if i.1 = j.1 then κ d i.2 j.2 * ((cardR (ι := ι) : ℂ))⁻¹ else 0 := by
  have hroot : (foldRoot hc hη hκ).root = foldInv2 (ι := ι) c η := rfl
  by_cases hx : i.1 = j.1
  · rw [if_pos hx]
    simp only [pgmEffect, hroot, foldInv2, foldState, if_pos hx,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, if_pos rfl, one_mul]
    -- 目标形如 `(√a)⁻¹ · (c·κ·√(uv)) · (√b)⁻¹ = κ · |Q|⁻¹`
    have key := sqrt_inv_key (ι := ι) (c := c) hc (hη i.1 i.2) (hη j.1 j.2)
    calc (((Real.sqrt (c * cardR (ι := ι) * η i.1 i.2))⁻¹ : ℝ) : ℂ) *
          ((c : ℂ) * κ d i.2 j.2 * ((Real.sqrt (η i.1 i.2 * η j.1 j.2) : ℝ) : ℂ)) *
          (((Real.sqrt (c * cardR (ι := ι) * η j.1 j.2))⁻¹ : ℝ) : ℂ)
        = κ d i.2 j.2 * ((c : ℂ) * ((Real.sqrt (η i.1 i.2 * η j.1 j.2) : ℝ) : ℂ) *
            (((Real.sqrt (c * cardR (ι := ι) * η i.1 i.2))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (c * cardR (ι := ι) * η j.1 j.2))⁻¹ : ℝ) : ℂ)) := by ring
      _ = κ d i.2 j.2 * ((cardR (ι := ι) : ℂ))⁻¹ := by rw [key]
  · rw [if_neg hx]
    simp only [pgmEffect, hroot, foldInv2, foldState, if_neg hx, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.diagonal_apply, if_pos rfl, one_mul, mul_zero, zero_mul]

/-- 单纤维复合项的化简（`κ(w,v)κ(v,w) = 1`、`√(η_wη_v) = √η_w√η_v`、常数整理）。 -/
@[nolint unusedArguments] -- Keep the named `hc` hypothesis in the published interface.
theorem foldTerm_eq (hc : 0 < c) (hη : ∀ x w, 0 < η x w) (d : ι)
    (hκ1 : ∀ w v, κ d w v * κ d v w = 1) (x : X) (w v : W) :
    (κ d w v * ((cardR (ι := ι) : ℂ))⁻¹) *
        ((c : ℂ) * κ d v w * ((Real.sqrt (η x w * η x v) : ℝ) : ℂ))
      = ((c / cardR (ι := ι) : ℝ) : ℂ) *
        (((Real.sqrt (η x w) * Real.sqrt (η x v) : ℝ)) : ℂ) := by
  have hsq : ((Real.sqrt (η x w * η x v) : ℝ) : ℂ)
      = ((Real.sqrt (η x w) : ℝ) : ℂ) * ((Real.sqrt (η x v) : ℝ) : ℂ) := by
    rw [Real.sqrt_mul (le_of_lt (hη x w))]
    push_cast
    ring
  rw [hsq]
  calc (κ d w v * ((cardR (ι := ι) : ℂ))⁻¹) *
        ((c : ℂ) * κ d v w * (((Real.sqrt (η x w) : ℝ) : ℂ) * ((Real.sqrt (η x v) : ℝ) : ℂ)))
      = ((c : ℂ) * ((cardR (ι := ι) : ℂ))⁻¹) * (κ d w v * κ d v w) *
        (((Real.sqrt (η x w) : ℝ) : ℂ) * ((Real.sqrt (η x v) : ℝ) : ℂ)) := by ring
    _ = ((c : ℂ) * ((cardR (ι := ι) : ℂ))⁻¹) * 1 *
        (((Real.sqrt (η x w) : ℝ) : ℂ) * ((Real.sqrt (η x v) : ℝ) : ℂ)) := by rw [hκ1]
    _ = ((c / cardR (ι := ι) : ℝ) : ℂ) *
        (((Real.sqrt (η x w) * Real.sqrt (η x v) : ℝ)) : ℂ) := by
        rw [div_eq_mul_inv]
        push_cast
        ring

end Folded

end G4Interface
