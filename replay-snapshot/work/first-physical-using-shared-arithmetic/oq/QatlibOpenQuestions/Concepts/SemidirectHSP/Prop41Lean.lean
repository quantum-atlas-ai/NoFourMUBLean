/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# Prop41Lean · Proposition 41′ 的 Lean 证明体：显式成功率 + 下界衔接

对应任务：`routes/R2-pgm-extension.md` §7（Prop 41′：P_succ ≥ φ(q₁)φ(q₂)p/(q₁q₂)²）。
承接 `G1T40.lean`（Theorem 40′ 公式层 + 块内单射情形的显式计算），本文件把
Prop 41′ 从「谓词陈述」推进为「可证定理」，按诚实分级组织：

## 分级总览

**A 级（完整已证定理，无 sorry）：**
1. **引理 C3 的抽象化（权重不等式）**——对任意 x（不需要任何单射性），只要
   分组纤维 η_w^{x} ≤ L（`sqrtMul_sqrtSum_ge_cast`），就有
   `√L·∑_w √η_w ≥ m`，进而（L·p = m 时）`(∑_w √η_w)² ≥ m·p`
   （`sqrtSum_sq_ge_mul`）。这正是 R2 笔记 §7 引理 C3 的核心步骤。
2. **Prop 41′ 的求和论证（以 FiberBound 为显式假设）**——
   `psuccFormula_ge_of_fiberBound`：若每个 x ∈ Q× 的纤维 ≤ L 且 L·p = m，
   则 `P_succ ≥ φ(q₁)φ(q₂)p/(q₁q₂)²`。除 FiberBound 外全部证毕：
   逐 x 权重下界 + 只对 Q× 求和 + `|Q×| = φ(q₁)φ(q₂)`（`card_QxFinset`，
   涉及 ZMod 值域与 totient 筛的双分量计数）。
3. **数论不等式**——`totient_mul_le_of_le`：p ≤ m 时 φ(q₁)φ(q₂)p ≤ q₁q₂·m
   （φ(n) ≤ n 的直接推论，不需要 √(n/2) 下界）。
4. **块内单射情形的显式推论**——`prop41_of_global_injective`：全局单射
   （η_w ∈ {0,1}）+ p ≤ m 时 Prop41_statement 成立：
   P_succ = m/(q₁q₂)（复用 G1T40 的 `psuccFormula_eq_of_injective`）≥ 下界。

**C 级（定义/假设，未证其数学内容）：**
- `FiberBound`：替代引理 C1/C2 的显式假设（每个 x ∈ Q× 的分组纤维 ≤ L）。
  从 ν_{t,i} ≠ 1 推出 FiberBound（即 M^{(b,i)} = ∑ν^j 的逐分量块内单射 +
  联合单射）是 R2 笔记 §7 引理 C1/C2 的数论内容，本文件未形式化——
  这是 Prop 41′ 完整化的剩余缺口。
- p ≤ m 假设：m_t = p^{k−t} 在非末层（t < k）自动满足；末层 t = k 时 m = 1
  （阿贝尔分支，直接用阿贝尔 HSP，不需要本下界）。

不证（留待后续）：引理 C1/C2（ν ≠ 1 ⇒ FiberBound）、PGM 算子矩阵级构造。
-/
module

public import QatlibOpenQuestions.Concepts.SemidirectHSP.G1T40

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false

open Finset G1T40

noncomputable section

namespace Prop41Lean

/-! ## 0. 记号沿用说明 -/

/- 设定与 `G1T40.lean` 一致：`Q = ZMod q1 × ZMod q2`（对偶假设类），
`M1 : Fin m → ZMod q1`、`M2 : Fin m → ZMod q2` 是两分量的块内计数序列
（对应 M^{(b,i)}），分组变量 `w = (x₁M^{(b,1)}, x₂M^{(b,2)})`，
重数 `η_w^{x} = |S_w^{x}|`（G1T40.eta），单副本 PGM 成功率公式
`psuccFormula = (1/(q₁q₂)²m)·∑_x (∑_w √η_w^{x})²`（Theorem 40′ RHS）。
下界 `Prop41_bound = φ(q₁)φ(q₂)p/(q₁q₂)²`。 -/

/-! ## A. 引理 C3 的抽象化：纤维权重不等式（完整已证） -/

/-- **A1（引理 C3 核心）**：对任意 `x`（不需要单射性），若每个分组纤维
`η_w^{x} ≤ L`，则 `√L·∑_w √η_w^{x} ≥ m`。
证明：`η ≤ L` 时 `η ≤ √η·√L`（`η² ≤ ηL` 两边开方），逐项求和，
再用 `∑_w η_w^{x} = m`（每个 b 恰属一个 S_w）。 -/
lemma sqrtMul_sqrtSum_ge_cast {q1 q2 m L : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x : ZMod q1 × ZMod q2)
    (hfib : ∀ w : ZMod q1 × ZMod q2, eta M1 M2 x w ≤ L) :
    Real.sqrt (((L : ℕ) : ℝ)) * sqrtSum M1 M2 x ≥ ((m : ℕ) : ℝ) := by
  have hsum : sqrtSum M1 M2 x
      = ∑ w : ZMod q1 × ZMod q2, Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ)) := rfl
  have h1 : ∀ w : ZMod q1 × ZMod q2,
      ((eta M1 M2 x w : ℕ) : ℝ)
        ≤ Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ)) * Real.sqrt (((L : ℕ) : ℝ)) := by
    intro w
    have hpos : (0 : ℝ) ≤ ((eta M1 M2 x w : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : ((eta M1 M2 x w : ℕ) : ℝ) ≤ ((L : ℕ) : ℝ) := Nat.cast_le.mpr (hfib w)
    have hsq : ((eta M1 M2 x w : ℕ) : ℝ) ^ 2
        ≤ ((eta M1 M2 x w : ℕ) : ℝ) * ((L : ℕ) : ℝ) := by
      rw [pow_two]
      exact le_trans (mul_le_mul_of_nonneg_right hle hpos) (by rw [mul_comm])
    calc ((eta M1 M2 x w : ℕ) : ℝ)
        = Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ) ^ 2) := (Real.sqrt_sq hpos).symm
      _ ≤ Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ) * ((L : ℕ) : ℝ)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ)) * Real.sqrt (((L : ℕ) : ℝ)) :=
          Real.sqrt_mul hpos _
  rw [hsum, Finset.mul_sum, ge_iff_le]
  calc ((m : ℕ) : ℝ) = (∑ w : ZMod q1 × ZMod q2, ((eta M1 M2 x w : ℕ) : ℝ)) := by
        rw [← Nat.cast_sum, sum_eta_eq_card]
    _ ≤ (∑ w : ZMod q1 × ZMod q2,
          Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ)) * Real.sqrt (((L : ℕ) : ℝ))) :=
        Finset.sum_le_sum (fun w _ => h1 w)
    _ = (∑ w : ZMod q1 × ZMod q2,
          Real.sqrt (((L : ℕ) : ℝ)) * Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ))) :=
        Finset.sum_congr rfl (fun w _ => mul_comm _ _)

/-- **A2（引理 C3 结论）**：若每个纤维 `η_w^{x} ≤ L` 且 `L·p = m`
（即每块恰好贡献 p 个不同的 b，L = 块数 = m_t/p），则
`(∑_w √η_w^{x})² ≥ m·p`。这是 R2 笔记 §7 引理 C3 的
`（∑√η）² ≥ m_t·p` 步骤，对任意 x 成立（不需要 x ∈ Q×）。 -/
lemma sqrtSum_sq_ge_mul {q1 q2 m L p : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x : ZMod q1 × ZMod q2) (_hp : 0 < p) (hLp : L * p = m)
    (hfib : ∀ w : ZMod q1 × ZMod q2, eta M1 M2 x w ≤ L) :
    (sqrtSum M1 M2 x) ^ 2 ≥ (((m * p : ℕ) : ℝ)) := by
  have hLne : L ≠ 0 := by
    intro hc
    rw [hc, Nat.zero_mul] at hLp
    exact (NeZero.ne m) hLp.symm
  have hLpos : 0 < L := Nat.pos_of_ne_zero hLne
  have hsnn : (0 : ℝ) ≤ sqrtSum M1 M2 x := by
    rw [show sqrtSum M1 M2 x
        = ∑ w : ZMod q1 × ZMod q2, Real.sqrt (((eta M1 M2 x w : ℕ) : ℝ)) from rfl]
    exact Finset.sum_nonneg (fun w _ => Real.sqrt_nonneg _)
  have hkey := sqrtMul_sqrtSum_ge_cast M1 M2 x hfib
  have hrL : (0 : ℝ) ≤ Real.sqrt (((L : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have hsq2 : (((m : ℕ) : ℝ)) ^ 2
      ≤ (Real.sqrt (((L : ℕ) : ℝ)) * sqrtSum M1 M2 x) ^ 2 :=
    sq_le_sq' (le_trans (neg_nonpos.mpr (mul_nonneg hrL hsnn)) (Nat.cast_nonneg _)) hkey
  have hexpand : (Real.sqrt (((L : ℕ) : ℝ)) * sqrtSum M1 M2 x) ^ 2
      = ((L : ℕ) : ℝ) * (sqrtSum M1 M2 x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hmp : (((m : ℕ) : ℝ)) = (((L : ℕ) : ℝ)) * (((p : ℕ) : ℝ)) := by
    rw [← Nat.cast_mul, hLp]
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr hLpos)
  calc ((L : ℕ) : ℝ) * (((m * p : ℕ) : ℝ))
      = ((m : ℕ) : ℝ) ^ 2 := by
        rw [Nat.cast_mul, hmp]; ring
    _ ≤ (Real.sqrt (((L : ℕ) : ℝ)) * sqrtSum M1 M2 x) ^ 2 := hsq2
    _ = ((L : ℕ) : ℝ) * (sqrtSum M1 M2 x) ^ 2 := hexpand

/-! ## B. Q× 的计数：|Q×| = φ(q₁)·φ(q₂)（完整已证） -/

/-- 双分量单位筛 `Q× = {x ∈ Q : gcd(q₁, x₁) = 1 ∧ gcd(q₂, x₂) = 1}`
（R2 笔记 §1 记号表：|Q×| = φ(q₁)φ(q₂)）。 -/
def QxFinset {q1 q2 : ℕ} [NeZero q1] [NeZero q2] :
    Finset (ZMod q1 × ZMod q2) :=
  Finset.univ.filter (fun x : ZMod q1 × ZMod q2 =>
    Nat.Coprime q1 x.1.val ∧ Nat.Coprime q2 x.2.val)

/-- **B1**：单分量互素筛的基数 = φ(q)：
`{x : ZMod q | gcd(q, x.val) = 1}` 与 totient 筛 `{a < q | gcd(q, a) = 1}` 等基数
（`a ↦ (a : ZMod q)` 是 `range q` 到 `ZMod q` 的双射）。 -/
lemma card_coprime_filter_zmod {q : ℕ} [NeZero q] :
    (Finset.univ.filter (fun x : ZMod q => Nat.Coprime q x.val)).card
      = Nat.totient q := by
  have hrw : Nat.totient q
      = (Finset.range q |>.filter (fun a => Nat.Coprime q a)).card :=
    Nat.totient_eq_card_coprime q
  have hcongr : (Finset.range q |>.filter (fun a => Nat.Coprime q a)).card
      = (Finset.univ.filter (fun x : ZMod q => Nat.Coprime q x.val)).card := by
    refine Finset.card_bij (α := ℕ) (β := ZMod q)
      (s := (Finset.range q).filter (fun a => Nat.Coprime q a))
      (t := Finset.univ.filter (fun x : ZMod q => Nat.Coprime q x.val))
      (fun (a : ℕ) (_ : a ∈ (Finset.range q).filter (fun a => Nat.Coprime q a)) =>
        ((a : ZMod q))) ?_ ?_ ?_
    · intro a ha
      have hlt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_cast_of_lt hlt]
      exact (Finset.mem_filter.mp ha).2
    · intro a ha b hb hab
      have hlt_a : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hlt_b : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      rw [ZMod.natCast_eq_natCast_iff] at hab
      have hab2 : a % q = b % q := hab
      rwa [Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hab2
    · intro x hx
      refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x),
        (Finset.mem_filter.mp hx).2⟩, ?_⟩
      refine ZMod.val_injective q ?_
      rw [ZMod.val_natCast q x.val]
      exact Nat.mod_eq_of_lt (ZMod.val_lt x)
  rw [hrw, hcongr]

/-- **B2**：`|Q×| = φ(q₁)·φ(q₂)`（双分量筛 = 单分量 totient 筛乘积的
自然数对到 `ZMod q₁ × ZMod q2` 的逐分量 cast 像；逐分量 cast 在筛上单射，
故基数 = `φ(q₁)·φ(q₂)`，与单分量筛的 totient 定义直接对接）。 -/
lemma card_QxFinset {q1 q2 : ℕ} [NeZero q1] [NeZero q2] :
    (QxFinset (q1 := q1) (q2 := q2)).card = Nat.totient q1 * Nat.totient q2 := by
  set S1 : Finset ℕ := (Finset.range q1).filter (fun a => Nat.Coprime q1 a) with hS1def
  set S2 : Finset ℕ := (Finset.range q2).filter (fun a => Nat.Coprime q2 a) with hS2def
  have hphi1 : S1.card = Nat.totient q1 := (Nat.totient_eq_card_coprime q1).symm
  have hphi2 : S2.card = Nat.totient q2 := (Nat.totient_eq_card_coprime q2).symm
  -- 逐分量 cast（在 S1 ×ˢ S2 上单射）的像恰为 Q×
  have himg : (Finset.image
      (fun a : ℕ × ℕ => ((a.1 : ZMod q1), (a.2 : ZMod q2))) (S1 ×ˢ S2))
      = QxFinset (q1 := q1) (q2 := q2) := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, hax⟩
      obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp ha
      have lt1 : a.1 < q1 := Finset.mem_range.mp (Finset.mem_filter.mp ha1).1
      have lt2 : a.2 < q2 := Finset.mem_range.mp (Finset.mem_filter.mp ha2).1
      have hmem : ((a.1 : ZMod q1), (a.2 : ZMod q2))
          ∈ (Finset.univ : Finset (ZMod q1 × ZMod q2)).filter
              (fun y : ZMod q1 × ZMod q2 =>
                Nat.Coprime q1 y.1.val ∧ Nat.Coprime q2 y.2.val) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩
        · rw [ZMod.val_cast_of_lt lt1]
          exact (Finset.mem_filter.mp ha1).2
        · rw [ZMod.val_cast_of_lt lt2]
          exact (Finset.mem_filter.mp ha2).2
      rw [← hax]
      exact hmem
    · intro hx
      obtain ⟨_hmemx, hcx⟩ :=
        Finset.mem_filter.mp (show x ∈ (Finset.univ : Finset (ZMod q1 × ZMod q2)).filter
          (fun y : ZMod q1 × ZMod q2 =>
            Nat.Coprime q1 y.1.val ∧ Nat.Coprime q2 y.2.val) from hx)
      obtain ⟨hc1, hc2⟩ := hcx
      have m1 : x.1.val ∈ S1 := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ZMod.val_lt x.1), hc1⟩
      have m2 : x.2.val ∈ S2 := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ZMod.val_lt x.2), hc2⟩
      refine ⟨(x.1.val, x.2.val), Finset.mem_product.mpr ⟨m1, m2⟩, ?_⟩
      rw [ZMod.natCast_val x.1, ZMod.cast_id, ZMod.natCast_val x.2, ZMod.cast_id]
  have hinj : Set.InjOn (fun a : ℕ × ℕ => ((a.1 : ZMod q1), (a.2 : ZMod q2)))
      ↑(S1 ×ˢ S2) := by
    intro a ha b hb hab
    have hlt1 : a.1 < q1 := Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).1
    have hlt2 : b.1 < q1 := Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).1
    have hlt3 : a.2 < q2 := Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp ha).2).1
    have hlt4 : b.2 < q2 := Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp hb).2).1
    have e1 : ((a.1 : ZMod q1)) = ((b.1 : ZMod q1)) := congrArg Prod.fst hab
    have e2 : ((a.2 : ZMod q2)) = ((b.2 : ZMod q2)) := congrArg Prod.snd hab
    have n1 : a.1 = b.1 :=
      Eq.trans (ZMod.val_cast_of_lt hlt1).symm
        (Eq.trans (congrArg ZMod.val e1) (ZMod.val_cast_of_lt hlt2))
    have n2 : a.2 = b.2 :=
      Eq.trans (ZMod.val_cast_of_lt hlt3).symm
        (Eq.trans (congrArg ZMod.val e2) (ZMod.val_cast_of_lt hlt4))
    exact Prod.ext n1 n2
  calc (QxFinset (q1 := q1) (q2 := q2)).card
      = (Finset.image (fun a : ℕ × ℕ => ((a.1 : ZMod q1), (a.2 : ZMod q2)))
          (S1 ×ˢ S2)).card := by rw [himg]
    _ = (S1 ×ˢ S2).card := Finset.card_image_of_injOn hinj
    _ = S1.card * S2.card := Finset.card_product S1 S2
    _ = Nat.totient q1 * Nat.totient q2 := by rw [hphi1, hphi2]

/-! ## C. Prop 41′ 的求和论证（FiberBound 假设下完整已证） -/

/-- **C 级定义（显式假设）**：`FiberBound`——每个 `x ∈ Q×` 的分组纤维
`η_w^{x} ≤ L`。这是 R2 笔记 §7 引理 C1（逐分量块内单射）+ C2（联合单射）
的结论形式；从 `ν_{t,i} ≠ 1` 推出它是 Prop 41′ 完整化的剩余缺口（未形式化）。 -/
def FiberBound (q1 q2 m L : ℕ) [NeZero q1] [NeZero q2]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) : Prop :=
  ∀ x ∈ QxFinset (q1 := q1) (q2 := q2),
    ∀ w : ZMod q1 × ZMod q2, eta M1 M2 x w ≤ L

/-- **C1（Prop 41′ modulo C1/C2，完整已证）**：若每个 `x ∈ Q×` 的纤维 ≤ L
且 `L·p = m`，则 `P_succ ≥ φ(q₁)φ(q₂)p/(q₁q₂)²`。
求和链：Q× 上每项 `≥ m·p`（A2）→ `∑ ≥ |Q×|·m·p = φφ·m·p`（B2）→
`P = (1/(q²m))·∑ ≥ φφ·p/q²`。这正是 R2 笔记 §7 的最后两步
（引理 C3 + 求和），唯引理 C1/C2 的数论内容（FiberBound 的来源）被替换为假设。 -/
theorem psuccFormula_ge_of_fiberBound {q1 q2 m L p : ℕ}
    [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hp : 0 < p) (hLp : L * p = m) (hfib : FiberBound q1 q2 m L M1 M2) :
    psuccFormula M1 M2 ≥ Prop41_bound q1 q2 p := by
  have hQxsub : (QxFinset (q1 := q1) (q2 := q2)) ⊆ (Finset.univ : Finset (ZMod q1 × ZMod q2)) :=
    Finset.subset_univ (QxFinset (q1 := q1) (q2 := q2))
  have hsum : ((Nat.totient q1 * Nat.totient q2 * m * p : ℕ) : ℝ)
      ≤ (∑ x : ZMod q1 × ZMod q2, (sqrtSum M1 M2 x) ^ 2) := by
    calc ((Nat.totient q1 * Nat.totient q2 * m * p : ℕ) : ℝ)
        = (∑ _x ∈ QxFinset (q1 := q1) (q2 := q2), (((m * p : ℕ) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_QxFinset]
          push_cast
          ring
      _ ≤ (∑ x ∈ QxFinset (q1 := q1) (q2 := q2), (sqrtSum M1 M2 x) ^ 2) :=
          Finset.sum_le_sum
            (fun x hx => sqrtSum_sq_ge_mul M1 M2 x hp hLp (hfib x hx))
      _ ≤ (∑ x ∈ (Finset.univ : Finset (ZMod q1 × ZMod q2)),
            (sqrtSum M1 M2 x) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hQxsub
            (fun x _ _ => sq_nonneg _)
  have hq1 : q1 ≠ 0 := NeZero.ne q1
  have hq2 : q2 ≠ 0 := NeZero.ne q2
  have hm : m ≠ 0 := NeZero.ne m
  have hC2pos : (0 : ℝ) < (((q1 * q2 : ℕ) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (pow_ne_zero 2 (Nat.mul_ne_zero hq1 hq2)))
  have hCpos : (0 : ℝ) < ((q1 * q2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hq1) (Nat.pos_of_ne_zero hq2))
  have hC2mpos : (0 : ℝ) < ((((q1 * q2 : ℕ) ^ 2 * m : ℕ) : ℝ)) :=
    Nat.cast_pos.mpr (Nat.mul_pos
      (Nat.pos_of_ne_zero (pow_ne_zero 2 (Nat.mul_ne_zero hq1 hq2)))
      (Nat.pos_of_ne_zero hm))
  calc (((Nat.totient q1 * Nat.totient q2 * p : ℕ) : ℝ))
        / (((q1 * q2 : ℕ) ^ 2 : ℕ) : ℝ)
      = ((Nat.totient q1 * Nat.totient q2 * m * p : ℕ) : ℝ)
          / ((((q1 * q2 : ℕ) ^ 2 * m : ℕ) : ℝ)) := by
        have hC2ne : (((q1 * q2 : ℕ) ^ 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hC2pos
        have hC2mne : ((((q1 * q2 : ℕ) ^ 2 * m : ℕ) : ℝ)) ≠ 0 := ne_of_gt hC2mpos
        rw [div_eq_div_iff hC2ne hC2mne]
        push_cast
        ring
    _ = ((((q1 * q2 : ℕ) ^ 2 * m : ℕ) : ℝ))⁻¹
          * ((Nat.totient q1 * Nat.totient q2 * m * p : ℕ) : ℝ) :=
        div_eq_inv_mul (((Nat.totient q1 * Nat.totient q2 * m * p : ℕ) : ℝ))
          ((((q1 * q2 : ℕ) ^ 2 * m : ℕ) : ℝ))
    _ ≤ ((((q1 * q2 : ℕ) ^ 2 * m : ℕ) : ℝ))⁻¹
          * (∑ x : ZMod q1 × ZMod q2, (sqrtSum M1 M2 x) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = psuccFormula M1 M2 := rfl

/-- **C2**：C1 的 `Prop41_statement` 包装（与 G1T40 的谓词陈述对接）：
`FiberBound + L·p = m + p ≥ 1 ⟹ Prop41_statement`。 -/
theorem prop41_modulo_C1C2 {q1 q2 m L p : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hp : 0 < p) (hLp : L * p = m) (hfib : FiberBound q1 q2 m L M1 M2) :
    Prop41_statement M1 M2 p :=
  psuccFormula_ge_of_fiberBound M1 M2 hp hLp hfib

/-! ## D. 数论不等式 + 块内单射情形的显式推论（完整已证） -/

/-- **D1（数论不等式）**：`p ≤ m` 时 `φ(q₁)φ(q₂)·p ≤ q₁q₂·m`。
证明：φ(n) ≤ n（`Nat.totient_le`）给 φφ ≤ q₁q₂，再乘 p ≤ m。
不需要 φ(n) ≥ √(n/2) 类下界。 -/
theorem totient_mul_le_of_le {q1 q2 m p : ℕ} [_nonzeroQ1 : NeZero q1] [_nonzeroQ2 : NeZero q2]
    (hp : p ≤ m) :
    Nat.totient q1 * Nat.totient q2 * p ≤ q1 * q2 * m := by
  have h1 : Nat.totient q1 ≤ q1 := Nat.totient_le q1
  have h2 : Nat.totient q2 ≤ q2 := Nat.totient_le q2
  calc Nat.totient q1 * Nat.totient q2 * p ≤ q1 * q2 * p := by gcongr
    _ ≤ q1 * q2 * m := by gcongr

/-- **D2（块内单射情形的显式推论，诚实分级）**：全局单射
（即每个 `η_w^{x} ∈ {0,1}`，覆盖「有效支撑 = m_t 个不同 w」的情形，
`P_succ` 显式 = `m/(q₁q₂)`，复用 G1T40 的 `psuccFormula_eq_of_injective`）
且 `p ≤ m` 时，Prop41_statement 成立。
`p ≤ m` 在非末层（t < k，m_t = p^{k−t} ≥ p）自动满足；末层 m = 1 < p
是阿贝尔分支（直接用阿贝尔 HSP），本下界不被引用。 -/
theorem prop41_of_global_injective {q1 q2 m p : ℕ}
    [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hinj : ∀ x : ZMod q1 × ZMod q2, Function.Injective (wOf M1 M2 x))
    (hp : p ≤ m) :
    Prop41_statement M1 M2 p := by
  have hq1 : q1 ≠ 0 := NeZero.ne q1
  have hq2 : q2 ≠ 0 := NeZero.ne q2
  have hCpos : (0 : ℝ) < ((q1 * q2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hq1) (Nat.pos_of_ne_zero hq2))
  have hC2pos : (0 : ℝ) < (((q1 * q2 : ℕ) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (pow_ne_zero 2 (Nat.mul_ne_zero hq1 hq2)))
  show psuccFormula M1 M2 ≥ Prop41_bound q1 q2 p
  rw [psuccFormula_eq_of_injective M1 M2 hinj, Prop41_bound, ge_iff_le,
    div_le_div_iff₀ hC2pos hCpos]
  -- 目标：↑(φφ·p) · ↑(q₁q₂) ≤ ↑m · ↑((q₁q₂)²)
  have h3 : Nat.totient q1 * Nat.totient q2 * p * (q1 * q2)
      ≤ m * ((q1 * q2) ^ 2) := by
    calc Nat.totient q1 * Nat.totient q2 * p * (q1 * q2)
        ≤ q1 * q2 * m * (q1 * q2) :=
          Nat.mul_le_mul_right (q1 * q2) (totient_mul_le_of_le hp)
      _ = m * ((q1 * q2) ^ 2) := by ring
  have h3c : (((Nat.totient q1 * Nat.totient q2 * p * (q1 * q2) : ℕ) : ℝ))
      ≤ (((m * ((q1 * q2) ^ 2) : ℕ) : ℝ)) := Nat.cast_le.mpr h3
  simpa only [Nat.cast_mul, Nat.cast_pow] using h3c

end Prop41Lean
