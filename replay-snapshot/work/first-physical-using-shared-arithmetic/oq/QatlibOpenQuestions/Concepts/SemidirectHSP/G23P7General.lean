/-
G23P7General.lean —— R27 / "P7 的模型无关版" 的 Lean 侧（零 sorry）

对应 `routes/R27-p7-general.md`：
  * §2 加权 Cauchy–Schwarz（对偶证书的核）：`weighted_cs`
  * §2.2 对偶可行性 σ_d ⪯ Q Λ*：`dual_feas`
  * §2.3 对偶迹 = P*：`dual_trace`（∑_c S√η_c/(Qm) = S²/(Qm)）
  * §2.4 P* ≥ 1/Q（PGM 不劣于随机猜）：`sum_le_sq_sum_sqrt`
  * §3.2 亏量分解（逐项非负 + 望远镜恒等式）：`deficit_split`
  * §5.1 知识—成功率账本对 η̂ 的单调性：`ledger_mono`
  * §5.2 猜测误差 δ 的折损下界：`mismatch_penalty`

未形式化（诚实）：
  * "任意 POVM ⇒ P ≤ tr((∑_d E_d) Λ*) ≤ tr Λ*" 这一步需要有限维 Hilbert 空间上的
    POVM/算符迹的整套装置（E_d ⪰ 0、∑E_d ⪯ I、tr(AB) ≥ 0 for A,B ⪰ 0）；
    本文件把它的**标量核**（C–S）形式化，算符层留在纸面（§2.1 的两行证明）。
  * 复相位与压缩矩阵 N^{(d)}_{cc'} = ⟨S_c|E_d|S_c'⟩ 的相位对齐（§3.1 的等号分析）；
  * 一切复杂度陈述（Lean 里没有复杂度对象）。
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

namespace G23P7General

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

/-! ## 1. 加权 Cauchy–Schwarz（对偶证书的核心不等式）

`(∑ x z)² ≤ (∑ x)(∑ x z²)` 对 `x ≥ 0`。这是 `∑ √η_c z_c` 的界，等价于
"`diag(β)` 在 `β_c = S√η_c/(Qm)` 时控制住秩一算子 `u u†`（`u_c = √(η_c/(Qm))z_c`）"，
即 σ_d ⪯ Q Λ*。用 C–S 的标准形式以 `f = √x`、`g = √x z` 代入。 -/
theorem weighted_cs {ι : Type*} (s : Finset ι) (x z : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i ∈ s, x i * z i) ^ 2 ≤ (∑ i ∈ s, x i) * ∑ i ∈ s, x i * z i ^ 2 := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (x i))
    (fun i => Real.sqrt (x i) * z i)
  have h1 : ∀ i ∈ s, Real.sqrt (x i) * (Real.sqrt (x i) * z i) = x i * z i := by
    intro i _
    rw [← mul_assoc, Real.mul_self_sqrt (hx i)]
  have h2 : ∀ i ∈ s, (Real.sqrt (x i) * z i) ^ 2 = x i * z i ^ 2 := by
    intro i _
    rw [mul_pow, Real.sq_sqrt (hx i)]
  have h3 : ∀ i ∈ s, Real.sqrt (x i) ^ 2 = x i := by
    intro i _
    exact Real.sq_sqrt (hx i)
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h3, Finset.sum_congr rfl h2] at key
  exact key

/-- σ_d ⪯ Q Λ* 的标量核：`(∑ √η_c z_c)² ≤ (∑ √η_c)(∑ √η_c z_c²)`。
（把 `z_c = ⟨S_c|φ⟩` 读出即得，见 R27 §2.2。） -/
theorem dual_feas {ι : Type*} (s : Finset ι) (η z : ι → ℝ) (_hη : ∀ i, 0 ≤ η i) :
    (∑ i ∈ s, Real.sqrt (η i) * z i) ^ 2
      ≤ (∑ i ∈ s, Real.sqrt (η i)) * ∑ i ∈ s, Real.sqrt (η i) * z i ^ 2 :=
  weighted_cs s (fun i => Real.sqrt (η i)) z (fun i => Real.sqrt_nonneg (η i))

/-! ## 2. 对偶迹 = P*

`β_c = S √η_c / (Qm)`，`S = ∑ √η_c`。则 `tr Λ* = ∑ β_c = S²/(Qm) = P*`。 -/
theorem dual_trace {ι : Type*} (s : Finset ι) (η : ι → ℝ) (Q M : ℝ) :
    ∑ i ∈ s, (∑ j ∈ s, Real.sqrt (η j)) * Real.sqrt (η i) / (Q * M)
      = (∑ j ∈ s, Real.sqrt (η j)) ^ 2 / (Q * M) := by
  rw [← Finset.sum_div, ← Finset.mul_sum]
  ring

/-! ## 3. P* ≥ 1/Q：`∑ η ≤ (∑ √η)²`

（平凡但要用：`∑ η_c = m^N`，故 `P* = (∑√η)²/(Qm^N) ≥ 1/Q`，即 PGM 不劣于均匀猜。） -/
theorem sum_le_sq_sum_sqrt {ι : Type*} (s : Finset ι) (η : ι → ℝ) (hη : ∀ i, 0 ≤ η i) :
    ∑ i ∈ s, η i ≤ (∑ i ∈ s, Real.sqrt (η i)) ^ 2 := by
  have hexp : (∑ i ∈ s, Real.sqrt (η i)) ^ 2 = ∑ i ∈ s, ∑ j ∈ s,
      Real.sqrt (η i) * Real.sqrt (η j) := by
    rw [sq, Finset.sum_mul_sum]
  rw [hexp]
  refine Finset.sum_le_sum fun i hi => ?_
  calc η i = Real.sqrt (η i) * Real.sqrt (η i) := (Real.mul_self_sqrt (hη i)).symm
    _ ≤ ∑ j ∈ s, Real.sqrt (η i) * Real.sqrt (η j) :=
        Finset.single_le_sum
          (f := fun j => Real.sqrt (η i) * Real.sqrt (η j))
          (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hi

/-! ## 4. 亏量分解（望远镜 + 逐项非负）

`Y ≤ A ≤ B ≤ X` ⟹ `X − Y = (A−Y) + (B−A) + (X−B)`，三个括号都 ≥ 0。
（R27 §3.2：`Y = P·Qm^N`，`A` 是逐元素刚性项，`B` 是预算项，`X = P*·Qm^N`。） -/
theorem deficit_split {X A B Y : ℝ} (h1 : Y ≤ A) (h2 : A ≤ B) (h3 : B ≤ X) :
    0 ≤ A - Y ∧ 0 ≤ B - A ∧ 0 ≤ X - B ∧ X - Y = (A - Y) + (B - A) + (X - B) := by
  refine ⟨by linarith, by linarith, by linarith, by ring⟩

/-! ## 5. 知识—成功率账本

`P(η̂) = (∑ η_c / √η̂_c)² / (Q m^N)`（R27 定理 R27-4）。两条结构性事实： -/

/-- **单调性**：`η̂` 逐点变大（知道得更少）不会提高成功率。 -/
theorem ledger_mono {ι : Type*} (s : Finset ι) (η e₁ e₂ : ι → ℝ)
    (hη : ∀ i, 0 ≤ η i) (hpos : ∀ i, 0 < e₁ i) (hle : ∀ i, e₁ i ≤ e₂ i) :
    ∑ i ∈ s, η i / Real.sqrt (e₂ i) ≤ ∑ i ∈ s, η i / Real.sqrt (e₁ i) := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : 0 < Real.sqrt (e₁ i) := Real.sqrt_pos.mpr (hpos i)
  have h2 : Real.sqrt (e₁ i) ≤ Real.sqrt (e₂ i) := Real.sqrt_le_sqrt (hle i)
  exact div_le_div_of_nonneg_left (hη i) h1 h2

/-- **猜测误差 δ 的折损下界**：若逐类 `η_c/√η̂_c ≥ (1−δ)√η_c`，则
`P(η̂) ≥ (1−δ)² P*`（以未除 `Qm^N` 的形式陈述）。 -/
theorem mismatch_penalty {ι : Type*} (s : Finset ι) (η e : ι → ℝ) (δ : ℝ)
    (hη : ∀ i, 0 ≤ η i) (hδ : 0 ≤ 1 - δ)
    (h : ∀ i ∈ s, (1 - δ) * Real.sqrt (η i) ≤ η i / Real.sqrt (e i)) :
    (1 - δ) ^ 2 * (∑ i ∈ s, Real.sqrt (η i)) ^ 2
      ≤ (∑ i ∈ s, η i / Real.sqrt (e i)) ^ 2 := by
  have hsum : (1 - δ) * (∑ i ∈ s, Real.sqrt (η i)) ≤ ∑ i ∈ s, η i / Real.sqrt (e i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum h
  have h1 : 0 ≤ (1 - δ) * (∑ i ∈ s, Real.sqrt (η i)) :=
    mul_nonneg hδ (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  have h2 : 0 ≤ ∑ i ∈ s, η i / Real.sqrt (e i) :=
    Finset.sum_nonneg fun i _ => div_nonneg (hη i) (Real.sqrt_nonneg _)
  calc (1 - δ) ^ 2 * (∑ i ∈ s, Real.sqrt (η i)) ^ 2
      = ((1 - δ) * (∑ i ∈ s, Real.sqrt (η i))) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, η i / Real.sqrt (e i)) ^ 2 := by
        exact pow_le_pow_left₀ h1 hsum 2

end G23P7General
