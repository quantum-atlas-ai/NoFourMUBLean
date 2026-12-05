/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# G1-T40 · Theorem 40′（两分量 PGM 精确成功率）的陈述层形式化

对应任务：R2 路线 `routes/R2-pgm-extension.md`（Theorem 40′/Prop 41′ 完整推导）。

设定：两分量商群 `Q = ZMod q1 × ZMod q2`（对偶假设类 `d ∈ Q`），b-寄存器 `Fin m`
（m = m_t），块对角作用的双频率相位 `χ_d(w) = χ¹_{d₁}(w₁)·χ²_{d₂}(w₂)` 在分组变量
`w = (x₁M^{(b,1)}, x₂M^{(b,2)}) ∈ Q` 上完全解耦。特征标用抽象 `Bichar` 结构
（双加法性 + 非退化 + conj = 负指标）编码——即「本原单位根配对」的全部用到性质。

内容（全部无 sorry）：
1. ① 两分量陪集态系综：`wOf`（频率标记 b ↦ (x₁M^{(b,1)}, x₂M^{(b,2)})）、
   `eta`（块内单射重数 η_w^{x} = |S_w^{x}|）、`cosetKet`（含 1/√m_t 归一化的
   陪集纯态坐标）、`cosetState`（密度矩阵 σ_d = (1/q₁q₂)∑_x |φ_{x,d}⟩⟨φ_{x,d}|，
   附 Hermitian / PSD / Tr = 1）。
2. ② 平均态 `avgState = ∑_d σ_d`：**消叉项引理**
   - `avgState_apply`：矩阵元只在 `x = x′ ∧ w(b) = w(b′)` 非零、值为 1/m_t
     ——∑_d χ_d(w−v) = q₁q₂[w=v]（`sum_pairing`，引理 B）把所有 w ≠ v 交叉项消去；
   - `avgState_eq_diag`：等价对角形式 Σ = (1/m_t)∑_x∑_w η_w^{x}|x,S_w⟩⟨x,S_w|。
3. ③ 成功率公式 `psuccFormula`（Theorem 40′ 的 RHS）作为 def；
4. ④ d-无关引理：`perHypPhase`（逐假设成功率 tr(E_d σ_d) 的相位显式编码）
   满足 `theorem40 : perHypPhase d = psuccFormula`（相位成对相消）与
   `perHypPhase_d_independent`。
5. ⑤ Prop 41′ 下界作为谓词陈述 `Prop41_statement`（仅陈述，不证）；
   可做部分已证：块内单射情形显式计算 `(∑_w √η_w)² = m_t²`、
   `psuccFormula = m_t/(q₁q₂)`。

不证（留待后续）：Prop 41′ 完整下界（引理 C1–C3 的计数论证）、PGM 算子
Σ^{-1/2} σ_c Σ^{-1/2} 的矩阵级构造。
-/
module

public import Mathlib.Data.Nat.Totient
public import QatlibOpenQuestions.Concepts.SemidirectHSP.G1R1

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false

open ComplexOrder ComplexConjugate Complex Matrix Finset G1R1

noncomputable section

namespace G1T40

/-! ## 0. 抽象双特征标（本原单位根配对的全部用到性质） -/

/-- 双加法特征标 `χ : ZMod q → ZMod q → ℂ`（`χ_d(u) = ω_q^{du}`，ω_q 本原 q 次根）：
第二个分量是加法特征标、第一个分量平移对应乘法、非退化（χ₁(u) = 1 ⇒ u = 0）、
共轭 = 负指标。 -/
structure Bichar (q : ℕ) where
  chi : ZMod q → ZMod q → ℂ
  chi_zero : ∀ d, chi d 0 = 1
  chi_add : ∀ d u v, chi d (u + v) = chi d u * chi d v
  chi_add' : ∀ d e u, chi (d + e) u = chi d u * chi e u
  chi_nondegen : ∀ u, chi 1 u = 1 → u = 0
  chi_conj : ∀ d u, conj (chi d u) = chi d (-u)

lemma bichar_ne_zero {q : ℕ} (c : Bichar q) (d u : ZMod q) : c.chi d u ≠ 0 := by
  intro hc
  have h := c.chi_add d u (-u)
  rw [add_neg_cancel, c.chi_zero d, hc, zero_mul] at h
  exact one_ne_zero h

lemma bichar_ne_one_of_ne_zero {q : ℕ} (c : Bichar q) {u : ZMod q} (hu : u ≠ 0) :
    c.chi 1 u ≠ 1 := fun hc => hu (c.chi_nondegen u hc)

/-- **特征标正交性**（引理 B 的单分量版）：`∑_d χ_d(u) = q·[u = 0]`。
证明：u ≠ 0 时平移 d ↦ d + 1 置换求和域，得 S = χ₁(u)·S，而 χ₁(u) ≠ 1。 -/
lemma bichar_sum_apply {q : ℕ} [NeZero q] (c : Bichar q) (u : ZMod q) :
    (∑ d : ZMod q, c.chi d u) = if u = 0 then ((q : ℕ) : ℂ) else 0 := by
  by_cases h : u = 0
  · subst h
    rw [if_pos rfl, Finset.sum_congr rfl
      (fun (d : ZMod q) (_ : d ∈ Finset.univ) => c.chi_zero d), Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card]
  · rw [if_neg h]
    have hne1 : c.chi 1 u ≠ 1 := bichar_ne_one_of_ne_zero c h
    have hshift : (∑ d : ZMod q, c.chi (d + 1) u) = (∑ d : ZMod q, c.chi d u) :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ (fun _ => rfl)
    have hEq : (∑ d : ZMod q, c.chi d u) * c.chi 1 u = (∑ d : ZMod q, c.chi d u) := by
      rw [Finset.sum_mul, ← hshift, Finset.sum_congr rfl
        (fun (d : ZMod q) (_ : d ∈ Finset.univ) => (c.chi_add' d 1 u).symm)]
    rcases eq_or_ne (∑ d : ZMod q, c.chi d u) 0 with h0 | h0
    · rw [h0]
    · exfalso
      refine absurd (mul_right_cancel₀ h0 ?_) hne1
      calc c.chi 1 u * (∑ d : ZMod q, c.chi d u)
          = (∑ d : ZMod q, c.chi d u) := by rw [mul_comm]; exact hEq
        _ = 1 * (∑ d : ZMod q, c.chi d u) := (one_mul _).symm

/-! ## 1. 两分量配对（双频率相位）与引理 B -/

/-- 两分量配对 `χ_d(w) = χ¹_{d₁}(w₁)·χ²_{d₂}(w₂)`：双频率相位在 w 上解耦。 -/
def pairing {q1 q2 : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (d w : ZMod q1 × ZMod q2) : ℂ := c1.chi d.1 w.1 * c2.chi d.2 w.2

lemma pairing_apply {q1 q2 : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (d w : ZMod q1 × ZMod q2) :
    pairing c1 c2 d w = c1.chi d.1 w.1 * c2.chi d.2 w.2 := rfl

/-- 相位差的乘积形式：`χ_d(w)·conj(χ_d(v)) = χ_d(w − v)`。 -/
lemma bichar_mul_conj {q : ℕ} (c : Bichar q) (d u v : ZMod q) :
    c.chi d u * conj (c.chi d v) = c.chi d (u - v) := by
  rw [c.chi_conj, ← c.chi_add, show u - v = u + -v from sub_eq_add_neg u v]

lemma pairing_mul_conj {q1 q2 : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (d w v : ZMod q1 × ZMod q2) :
    pairing c1 c2 d w * conj (pairing c1 c2 d v) = pairing c1 c2 d (w - v) := by
  have h1 : c1.chi d.1 w.1 * conj (c1.chi d.1 v.1) = c1.chi d.1 (w.1 - v.1) :=
    bichar_mul_conj c1 d.1 w.1 v.1
  have h2 : c2.chi d.2 w.2 * conj (c2.chi d.2 v.2) = c2.chi d.2 (w.2 - v.2) :=
    bichar_mul_conj c2 d.2 w.2 v.2
  calc pairing c1 c2 d w * conj (pairing c1 c2 d v)
      = (c1.chi d.1 w.1 * conj (c1.chi d.1 v.1)) *
        (c2.chi d.2 w.2 * conj (c2.chi d.2 v.2)) := by
        rw [pairing_apply, pairing_apply, conj_mulD]; ring
    _ = c1.chi d.1 (w.1 - v.1) * c2.chi d.2 (w.2 - v.2) := by rw [h1, h2]
    _ = pairing c1 c2 d (w - v) := rfl

/-- 模长平方恒为一：`χ_d(u)·conj(χ_d(u)) = 1`。 -/
lemma pairing_mul_conj_self {q1 q2 : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (d u : ZMod q1 × ZMod q2) :
    pairing c1 c2 d u * conj (pairing c1 c2 d u) = (1 : ℂ) := by
  rw [pairing_mul_conj, show ((u : ZMod q1 × ZMod q2) - u) = 0 from sub_self u]
  show c1.chi d.1 0 * c2.chi d.2 0 = 1
  rw [c1.chi_zero, c2.chi_zero, mul_one]

/-- 单分量带 conj 的正交性：`∑_d χ_d(u)·conj(χ_d(v)) = q·[u = v]`。 -/
lemma bichar_sum_mul_conj {q : ℕ} [NeZero q] (c : Bichar q) (u v : ZMod q) :
    (∑ d : ZMod q, c.chi d u * conj (c.chi d v))
      = if u = v then ((q : ℕ) : ℂ) else 0 := by
  rw [Finset.sum_congr rfl
    (fun (d : ZMod q) (_ : d ∈ Finset.univ) => bichar_mul_conj c d u v),
    bichar_sum_apply c (u - v)]
  by_cases h : u = v
  · subst h
    rw [if_pos rfl, sub_self, if_pos rfl]
  · rw [if_neg h, if_neg (fun hc : u - v = 0 => h (sub_eq_zero.mp hc))]

/-- 配对求和的分组：`pairing (d, e)` 拆成两分量乘积（含 y 的因子在前，
便于 `Finset.sum_mul`）。 -/
lemma pairing_split {q1 q2 : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (d : ZMod q1) (e : ZMod q2) (w v : ZMod q1 × ZMod q2) :
    (pairing c1 c2 (d, e) w * conj (pairing c1 c2 (d, e) v))
      = (c2.chi e w.2 * conj (c2.chi e v.2)) * (c1.chi d w.1 * conj (c1.chi d v.1)) := by
  show c1.chi d w.1 * c2.chi e w.2 * conj (c1.chi d v.1 * c2.chi e v.2)
      = (c2.chi e w.2 * conj (c2.chi e v.2)) * (c1.chi d w.1 * conj (c1.chi d v.1))
  rw [conj_mulD]; ring

/-- **引理 B（两分量求和消叉）**：`∑_{d ∈ Q} χ_d(w)·conj(χ_d(v)) = q₁q₂·[w = v]`。
两个单分量正交性之积。 -/
lemma sum_pairing {q1 q2 : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (w v : ZMod q1 × ZMod q2) :
    (∑ d : ZMod q1 × ZMod q2, pairing c1 c2 d w * conj (pairing c1 c2 d v))
      = if w = v then (((q1 * q2 : ℕ) : ℂ)) else 0 := by
  have hinner : ∀ x : ZMod q1,
      (∑ y : ZMod q2, pairing c1 c2 (x, y) w * conj (pairing c1 c2 (x, y) v))
        = (c1.chi x w.1 * conj (c1.chi x v.1)) *
          (∑ y : ZMod q2, c2.chi y w.2 * conj (c2.chi y v.2)) := by
    intro x
    rw [Finset.sum_congr (M := ℂ) rfl
      (fun (y : ZMod q2) (_ : y ∈ Finset.univ) => pairing_split c1 c2 x y w v),
      ← Finset.sum_mul]
    exact mul_comm _ _
  rw [Fintype.sum_prod_type, Finset.sum_congr (M := ℂ) rfl
    (fun (x : ZMod q1) (_ : x ∈ Finset.univ) => hinner x), ← Finset.sum_mul,
    bichar_sum_mul_conj c2 w.2 v.2, bichar_sum_mul_conj c1 w.1 v.1]
  by_cases hwv : w = v
  · subst hwv
    rw [if_pos rfl, if_pos rfl, if_pos rfl, ← Nat.cast_mul]
  · rw [if_neg hwv]
    rcases eq_or_ne w.1 v.1 with h1 | h1
    · rcases eq_or_ne w.2 v.2 with h2 | h2
      · exfalso
        have hz : (w - v) = 0 := by
          show (w.1 - v.1, w.2 - v.2) = (0, 0)
          rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]
        exact hwv (sub_eq_zero.mp hz)
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-! ## 2. 通用小引理 -/

/-- 四重指示子的双重求和：只有 (A, W) 处幸存。 -/
lemma quad_indicator_sum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A A' : ι) (W W' : κ) :
    (∑ x : ι, ∑ y : κ, (if A = x ∧ A' = x ∧ W = y ∧ W' = y then (1 : ℂ) else 0))
      = if A = A' ∧ W = W' then (1 : ℂ) else 0 := by
  by_cases h1 : A = A'
  · subst h1
    by_cases h2 : W = W'
    · subst h2
      have hinner : ∀ x : ι,
          (∑ y : κ, (if A = x ∧ A = x ∧ W = y ∧ W = y then (1 : ℂ) else 0))
            = if A = x then (1 : ℂ) else 0 := by
        intro x
        by_cases hx : A = x
        · subst hx
          simp
        · rw [Finset.sum_eq_zero (fun y (_ : y ∈ (Finset.univ : Finset κ)) =>
            if_neg (fun hc : A = x ∧ A = x ∧ W = y ∧ W = y => hx hc.1)), if_neg hx]
      rw [Finset.sum_congr (M := ℂ) rfl
        (fun (x : ι) (_ : x ∈ (Finset.univ : Finset ι)) => hinner x)]
      simp
    · rw [if_neg (fun hc : A = A ∧ W = W' => h2 hc.2)]
      exact Finset.sum_eq_zero (fun x (_ : x ∈ (Finset.univ : Finset ι)) =>
        Finset.sum_eq_zero (fun y (_ : y ∈ (Finset.univ : Finset κ)) =>
          if_neg (fun hc : A = x ∧ A = x ∧ W = y ∧ W' = y => h2 (hc.2.2.1.trans hc.2.2.2.symm))))
  · rw [if_neg (fun hc : A = A' ∧ W = W' => h1 hc.1)]
    exact Finset.sum_eq_zero (fun x (_ : x ∈ (Finset.univ : Finset ι)) =>
      Finset.sum_eq_zero (fun y (_ : y ∈ (Finset.univ : Finset κ)) =>
        if_neg (fun hc : A = x ∧ A' = x ∧ W = y ∧ W' = y => h1 (hc.1.trans hc.2.1.symm))))

/-- 成对指标的指示子求和：只有 x 同时等于 a 与 b 的项幸存。 -/
lemma sum_if_pair {ι : Type} [Fintype ι] [DecidableEq ι] (V : ι → ℂ) (a b : ι) :
    (∑ x : ι, (if a = x ∧ b = x then V x else 0)) = if a = b then V a else 0 := by
  by_cases h : a = b
  · subst h
    simp [and_self]
  · rw [if_neg h, Finset.sum_eq_zero]
    intro x _
    rw [if_neg (fun hh : a = x ∧ b = x => h (hh.1.trans hh.2.symm))]

/-- 指示子双重求和（`W` 依赖 `x` 的形式）：只有 `x = A = A'` 且 `W1 x = W2 x` 处幸存。 -/
lemma quad_indicator_sum_dep {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A A' : ι) (W1 W2 : ι → κ) :
    (∑ x : ι, ∑ y : κ, (if A = x ∧ A' = x ∧ W1 x = y ∧ W2 x = y then (1 : ℂ) else 0))
      = if A = A' ∧ W1 A = W2 A then (1 : ℂ) else 0 := by
  by_cases h1 : A = A'
  · subst h1
    have hx : ∀ x : ι,
        (∑ y : κ, (if A = x ∧ A = x ∧ W1 x = y ∧ W2 x = y then (1 : ℂ) else 0))
          = if A = x then (if W1 x = W2 x then (1 : ℂ) else 0) else 0 := by
      intro x
      by_cases hA : A = x
      · subst hA
        rw [if_pos rfl]
        rw [Finset.sum_congr (M := ℂ) rfl (fun (y : κ) (_ : y ∈ (Finset.univ : Finset κ)) =>
          show ((if A = A ∧ A = A ∧ W1 A = y ∧ W2 A = y then (1 : ℂ) else 0) : ℂ)
            = (if W1 A = y ∧ W2 A = y then (1 : ℂ) else 0) by simp)]
        exact sum_if_pair (fun _ => (1 : ℂ)) (W1 A) (W2 A)
      · rw [if_neg hA]
        exact Finset.sum_eq_zero (fun y (_ : y ∈ (Finset.univ : Finset κ)) =>
          if_neg (fun hc : A = x ∧ A = x ∧ W1 x = y ∧ W2 x = y => hA hc.1))
    have hstep : (∑ x : ι, (if A = x then (if W1 x = W2 x then (1 : ℂ) else 0) else 0))
        = if W1 A = W2 A then (1 : ℂ) else 0 := by
      have hsingle : (∑ x : ι, (if A = x then (if W1 x = W2 x then (1 : ℂ) else 0) else 0))
          = ((if A = A then (if W1 A = W2 A then (1 : ℂ) else 0) else 0 : ℂ)) :=
        Finset.sum_eq_single A
          (fun x _ hxA => if_neg (fun hc : A = x => hxA hc.symm))
          (fun hn => absurd (Finset.mem_univ A) hn)
      rw [hsingle, if_pos rfl]
    by_cases h2 : W1 A = W2 A
    · rw [if_pos (And.intro rfl h2), Finset.sum_congr (M := ℂ) rfl
        (fun (x : ι) (_ : x ∈ (Finset.univ : Finset ι)) => hx x), hstep, if_pos h2]
    · rw [if_neg (fun hc : A = A ∧ W1 A = W2 A => h2 hc.2), Finset.sum_congr (M := ℂ) rfl
        (fun (x : ι) (_ : x ∈ (Finset.univ : Finset ι)) => hx x), hstep, if_neg h2]
  · rw [if_neg (fun hc : A = A' ∧ W1 A = W2 A => h1 hc.1)]
    exact Finset.sum_eq_zero (fun x (_ : x ∈ (Finset.univ : Finset ι)) =>
      Finset.sum_eq_zero (fun y (_ : y ∈ (Finset.univ : Finset κ)) =>
        if_neg (fun hc : A = x ∧ A' = x ∧ W1 x = y ∧ W2 x = y => h1 (hc.1.trans hc.2.1.symm))))

/-- 实数恒等式：`(1/√k)² = 1/k`。 -/
lemma sqrt_inv_mul_sqrt_inv_real (k : ℕ) :
    (((k : ℝ).sqrt)⁻¹ : ℝ) * (((k : ℝ).sqrt)⁻¹ : ℝ) = (((k : ℕ) : ℝ)⁻¹ : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hpos : (0:ℝ) < ((k:ℕ):ℝ) := Nat.cast_pos.mpr hk
    have hs : (((k:ℕ):ℝ).sqrt * ((k:ℕ):ℝ).sqrt) = ((k:ℕ):ℝ) := Real.mul_self_sqrt hpos.le
    have hne : ((k:ℕ):ℝ).sqrt ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    field_simp
    rw [pow_two, hs]

/-- 实数恒等式（k = 0 含）：`(1/√k)·conj(1/√k) = 1/k`（ℂ 形式）。 -/
lemma sqrt_inv_mul_sqrt_inv' (k : ℕ) :
    ((((k : ℝ).sqrt)⁻¹ : ℝ) : ℂ) * conj ((((k : ℝ).sqrt)⁻¹ : ℝ) : ℂ)
      = ((((k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj]
  exact sqrt_inv_mul_sqrt_inv_real k

/-- `z = r·z′` 的模长平方分解。 -/
lemma mul_conj_mul_conj {r z : ℂ} :
    (r * z) * conj (r * z) = (r * conj r) * (z * conj z) := by
  rw [conj_mulD]; ring

/-- 实数恒等式（ℂ 形式）：`↑k * ↑(k⁻¹) = 1`（k ≥ 1）。 -/
lemma cast_mul_cast_inv (k : ℕ) (hk : k ≠ 0) :
    ((k : ℕ) : ℂ) * ((((k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
  rw [show ((k : ℕ) : ℂ) = (((k : ℕ) : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (ne_of_gt (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))),
    Complex.ofReal_one]

/-! ## 3. ① 两分量陪集态系综 -/

/-- 全索引：x-块 × b-寄存器。 -/
abbrev T40Idx (q1 q2 m : ℕ) := (ZMod q1 × ZMod q2) × Fin m

/-- ① 频率标记：`w(b) = (x₁·M^{(b,1)}, x₂·M^{(b,2)})`
（`M1/M2 : Fin m → ZMod q_i` 抽象块内计数序列）。 -/
def wOf {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x : ZMod q1 × ZMod q2) (b : Fin m) : ZMod q1 × ZMod q2 :=
  (x.1 * M1 b, x.2 * M2 b)

lemma wOf_apply {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x : ZMod q1 × ZMod q2) (b : Fin m) :
    wOf M1 M2 x b = (x.1 * M1 b, x.2 * M2 b) := rfl

/-- ① 块内单射重数 `η_w^{x} = |S_w^{x}|`，`S_w^{x} = {b : w(b) = w}`。 -/
def eta {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x w : ZMod q1 × ZMod q2) : ℕ :=
  (Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)).card

/-- ① 重数正值判据：`b ∈ S_w^x` 时 `η_w^x ≥ 1`。 -/
lemma eta_pos {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x w : ZMod q1 × ZMod q2) {b : Fin m} (hb : wOf M1 M2 x b = w) :
    0 < eta M1 M2 x w :=
  Finset.card_pos.mpr ⟨b, by simp [hb]⟩

/-- ① 陪集纯态 `|φ_{x,d}⟩` 的坐标：
`(1/√m_t)·χ_d(w(b))`（x-块对角，即 x ≠ x′ 处为零）。 -/
def cosetKet {q1 q2 m : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x d : ZMod q1 × ZMod q2) : T40Idx q1 q2 m → ℂ :=
  fun i => if i.1 = x
    then ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) * pairing c1 c2 d (wOf M1 M2 x i.2)
    else 0

lemma cosetKet_apply {q1 q2 m : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (x d : ZMod q1 × ZMod q2)
    (i : T40Idx q1 q2 m) :
    cosetKet c1 c2 M1 M2 x d i
      = if i.1 = x
        then ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) * pairing c1 c2 d (wOf M1 M2 x i.2)
        else 0 := rfl

lemma ketBra_cosetKet_apply {q1 q2 m : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (x d : ZMod q1 × ZMod q2)
    (i j : T40Idx q1 q2 m) :
    ketBra (cosetKet c1 c2 M1 M2 x d) i j
      = if i.1 = x ∧ j.1 = x then
          ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) * pairing c1 c2 d (wOf M1 M2 x i.2) *
          conj ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) *
          conj (pairing c1 c2 d (wOf M1 M2 x j.2))
        else 0 := by
  simp only [ketBra_apply, cosetKet_apply]
  by_cases h1 : i.1 = x
  · by_cases h2 : j.1 = x
    · rw [if_pos h1, if_pos h2, if_pos (And.intro h1 h2), conj_mulD, conj_ofReal]; ring
    · rw [if_pos h1, if_neg h2, if_neg (fun hc : i.1 = x ∧ j.1 = x => h2 hc.2),
        map_zero (starRingEnd ℂ), mul_zero]
  · rw [if_neg h1, if_neg (fun hc : i.1 = x ∧ j.1 = x => h1 hc.1), zero_mul]

/-- ① 陪集态密度矩阵 `σ_d = (1/(q₁q₂))·∑_x |φ_{x,d}⟩⟨φ_{x,d}|`
（先验 1/q₁q₂；1/m_t 在 `cosetKet` 的归一化里）。 -/
def cosetState {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (d : ZMod q1 × ZMod q2) :
    Matrix (T40Idx q1 q2 m) (T40Idx q1 q2 m) ℂ :=
  ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
    ∑ x : ZMod q1 × ZMod q2, ketBra (cosetKet c1 c2 M1 M2 x d)

lemma cosetState_apply {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (d : ZMod q1 × ZMod q2)
    (i j : T40Idx q1 q2 m) :
    cosetState c1 c2 M1 M2 d i j
      = if i.1 = j.1 then
          ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
          ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) * pairing c1 c2 d (wOf M1 M2 i.1 i.2) *
          conj ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) *
          conj (pairing c1 c2 d (wOf M1 M2 j.1 j.2))
        else 0 := by
  rw [cosetState, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Finset.sum_congr (M := ℂ) rfl
      (fun (x : ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) =>
        ketBra_cosetKet_apply c1 c2 M1 M2 x d i j),
    sum_if_pair]
  by_cases h : i.1 = j.1
  · split
    · simp only [h]; ring
    · exact absurd h (by assumption)
  · simp only [if_neg h, mul_zero]

lemma cosetState_conjTranspose_eq {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (d : ZMod q1 × ZMod q2) :
    (cosetState c1 c2 M1 M2 d)ᴴ = cosetState c1 c2 M1 M2 d := by
  rw [cosetState, Matrix.conjTranspose_smul, star_eq_conj, conj_ofReal,
    Matrix.conjTranspose_sum,
    Finset.sum_congr rfl
      (fun (x : ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) =>
        ketBra_conjTranspose_eq (cosetKet c1 c2 M1 M2 x d))]

lemma cosetState_isHermitian {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (d : ZMod q1 × ZMod q2) :
    (cosetState c1 c2 M1 M2 d).IsHermitian :=
  cosetState_conjTranspose_eq c1 c2 M1 M2 d

lemma cosetState_posSemidef {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (d : ZMod q1 × ZMod q2) :
    (cosetState c1 c2 M1 M2 d).PosSemidef := by
  rw [cosetState]
  exact PosSemidef_smulR _
    (Matrix.posSemidef_sum Finset.univ
      (fun (x : ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) =>
        ketBra_posSemidef (cosetKet c1 c2 M1 M2 x d)))
    (((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) (by positivity)

/-- ① 密度矩阵性：`Tr σ_d = 1`（|χ_d|² = 1 归一化）。 -/
lemma cosetState_trace {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (d : ZMod q1 × ZMod q2) :
    (cosetState c1 c2 M1 M2 d).trace = 1 := by
  have hm : (0:ℝ) < ((m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hcoef2 : ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) * conj ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ)
      = ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := sqrt_inv_mul_sqrt_inv' m
  have hx : ∀ x : ZMod q1 × ZMod q2,
      (ketBra (cosetKet c1 c2 M1 M2 x d)).trace = (1 : ℂ) := by
    intro x
    show (∑ i : T40Idx q1 q2 m, ketBra (cosetKet c1 c2 M1 M2 x d) i i) = 1
    have hbv : ∀ b : Fin m,
        ketBra (cosetKet c1 c2 M1 M2 x d) (x, b) (x, b)
          = ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
      intro b
      rw [ketBra_apply, cosetKet_apply, if_pos rfl, mul_conj_mul_conj, hcoef2,
        pairing_mul_conj_self, mul_one]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (M := ℂ) x
      (fun x' _ hx' => ?_) (fun hn => absurd (Finset.mem_univ x) hn)]
    · rw [Finset.sum_congr (M := ℂ) rfl (fun (b : Fin m) (_ : b ∈ Finset.univ) => hbv b),
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      push_cast
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m))
    ·  simp [ketBra_apply, cosetKet_apply, if_neg hx']
  rw [cosetState, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum,
    Finset.sum_congr (M := ℂ) rfl
      (fun (x : ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) => hx x),
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
    ZMod.card, ZMod.card]
  have hq : ((q1 * q2 : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q1))
      (Nat.cast_ne_zero.mpr (NeZero.ne q2))
  have hqc : ((q1 : ℕ) : ℂ) * ((q2 : ℕ) : ℂ) ≠ 0 := by
    rw [← Nat.cast_mul, Nat.cast_ne_zero]
    exact mul_ne_zero (NeZero.ne q1) (NeZero.ne q2)
  push_cast
  exact inv_mul_cancel₀ hqc

/-- ② 平均态 `Σ = ∑_d σ_d`（未归一化；对应 R2 笔记 §4 的 Σ_t）。 -/
def avgState {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) :
    Matrix (T40Idx q1 q2 m) (T40Idx q1 q2 m) ℂ :=
  ∑ d : ZMod q1 × ZMod q2, cosetState c1 c2 M1 M2 d

/-! ## 4. ② 消叉项引理（核心） -/

/-- **② 消叉项引理（矩阵元形式）**：平均态 `Σ = ∑_d σ_d` 的矩阵元只在
`x = x′ ∧ w(b) = w(b′)` 时非零、值为 `1/m_t`——
`∑_d χ_d(w−v) = q₁q₂[w = v]`（引理 B）把不同分组 w ≠ v 的交叉项完全消去，
Σ 在正交基 `{|x,S_w⟩}` 上对角。 -/
lemma avgState_apply {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (i j : T40Idx q1 q2 m) :
    avgState c1 c2 M1 M2 i j
      = if i.1 = j.1 ∧ wOf M1 M2 i.1 i.2 = wOf M1 M2 j.1 j.2
        then ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  show (∑ d : ZMod q1 × ZMod q2, cosetState c1 c2 M1 M2 d) i j = _
  rw [Matrix.sum_apply, Finset.sum_congr rfl
    (fun (d : ZMod q1 × ZMod q2) (_ : d ∈ Finset.univ) =>
      cosetState_apply c1 c2 M1 M2 d i j)]
  by_cases hxy : i.1 = j.1
  · simp only [if_pos hxy]
    have hm : (0:ℝ) < ((m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
    have hcoef : conj ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) * ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ)
        = ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj]
      field_simp [Real.mul_self_sqrt hm.le, Real.sqrt_ne_zero'.mpr hm]
      rw [pow_two, Real.mul_self_sqrt hm.le]
    have hterm : ∀ d : ZMod q1 × ZMod q2,
        ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) *
          pairing c1 c2 d (wOf M1 M2 i.1 i.2) *
          conj ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) *
          conj (pairing c1 c2 d (wOf M1 M2 j.1 j.2))
        = ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
          (pairing c1 c2 d (wOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (wOf M1 M2 j.1 j.2))) := by
      intro d
      rw [← hcoef]; ring
    have hstep1 : (∑ d : ZMod q1 × ZMod q2,
        ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) *
          pairing c1 c2 d (wOf M1 M2 i.1 i.2) *
          conj ((((m : ℝ).sqrt)⁻¹ : ℝ) : ℂ) *
          conj (pairing c1 c2 d (wOf M1 M2 j.1 j.2)))
      = (∑ d : ZMod q1 × ZMod q2,
        ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
          (pairing c1 c2 d (wOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (wOf M1 M2 j.1 j.2)))) :=
      Finset.sum_congr (M := ℂ) rfl
        (fun (d : ZMod q1 × ZMod q2) (_ : d ∈ Finset.univ) => hterm d)
    have hfact : (∑ d : ZMod q1 × ZMod q2,
        ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
          (pairing c1 c2 d (wOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (wOf M1 M2 j.1 j.2))))
      = ((((q1 * q2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
        (∑ d : ZMod q1 × ZMod q2,
          (pairing c1 c2 d (wOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (wOf M1 M2 j.1 j.2)))) :=
      (Finset.mul_sum _ _ _).symm
    refine Eq.trans hstep1 ?_
    rw [hfact, sum_pairing]
    rcases eq_or_ne (wOf M1 M2 i.1 i.2) (wOf M1 M2 j.1 j.2) with hw | hw
    · rw [if_pos hw, if_pos (And.intro hxy hw)]
      have hq : ((q1 : ℕ) : ℂ) * ((q2 : ℕ) : ℂ) ≠ 0 := by
        rw [← Nat.cast_mul, Nat.cast_ne_zero]
        exact mul_ne_zero (NeZero.ne q1) (NeZero.ne q2)
      have hmz : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      push_cast
      rw [mul_right_comm, inv_mul_cancel₀ hq, one_mul]
    · rw [if_neg hw, mul_zero,
        if_neg (fun hc : i.1 = j.1 ∧ wOf M1 M2 i.1 i.2 = wOf M1 M2 j.1 j.2 => hw hc.2)]
  · simp only [if_neg hxy]
    rw [Finset.sum_eq_zero (fun (d : ZMod q1 × ZMod q2) (_ : d ∈ Finset.univ) => rfl),
      if_neg (fun hc : i.1 = j.1 ∧ wOf M1 M2 i.1 i.2 = wOf M1 M2 j.1 j.2 => hxy hc.1)]

/-- ② 分组向量 `|x, S_w⟩` 的坐标（`η_w > 0` 时按 1/√η_w 归一化；
`η_w = 0` 时恒零，自动不在支撑里）。 -/
def SWket {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x w : ZMod q1 × ZMod q2) : T40Idx q1 q2 m → ℂ :=
  fun i => if i.1 = x ∧ i.2 ∈ Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)
    then ((((((eta M1 M2 x w : ℕ) : ℝ).sqrt)⁻¹ : ℝ) : ℂ))
    else 0

lemma ketBra_SWket_apply {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x w : ZMod q1 × ZMod q2) (i j : T40Idx q1 q2 m) :
    ketBra (SWket M1 M2 x w) i j
      = if i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧ wOf M1 M2 x j.2 = w
        then ((((eta M1 M2 x w : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [ketBra_apply, SWket, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : i.1 = x ∧ wOf M1 M2 x i.2 = w
  · by_cases h2 : j.1 = x ∧ wOf M1 M2 x j.2 = w
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1.1, h2.1, h1.2, h2.2⟩,
        sqrt_inv_mul_sqrt_inv' (eta M1 M2 x w)]
    · rw [if_pos h1, if_neg h2,
        if_neg (fun hc : i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧
          wOf M1 M2 x j.2 = w => h2 ⟨hc.2.1, hc.2.2.2⟩),
        map_zero (starRingEnd ℂ), mul_zero]
  · rw [if_neg h1,
      if_neg (fun hc : i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧
        wOf M1 M2 x j.2 = w => h1 ⟨hc.1, hc.2.2.1⟩), zero_mul]

/-- **② 消叉项引理（对角形式）**：
`Σ = (1/m_t)·∑_x ∑_w η_w^{x}·|x,S_w⟩⟨x,S_w|`
——交叉项消去后的等价形式（R2 笔记 §4 系；η_w = 0 的项恒为零）。 -/
lemma avgState_eq_diag {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) :
    avgState c1 c2 M1 M2
      = ((((m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ x : ZMod q1 × ZMod q2, ∑ w : ZMod q1 × ZMod q2,
          ((((eta M1 M2 x w : ℕ) : ℂ)) • ketBra (SWket M1 M2 x w)) := by
  funext i j
  have hentry : ∀ x w : ZMod q1 × ZMod q2,
      ((((eta M1 M2 x w : ℕ) : ℂ)) • ketBra (SWket M1 M2 x w)) i j
        = if i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧ wOf M1 M2 x j.2 = w
          then (1 : ℂ) else 0 := by
    intro x w
    rw [Matrix.smul_apply, smul_eq_mul, ketBra_SWket_apply]
    by_cases h1 : i.1 = x ∧ wOf M1 M2 x i.2 = w
    · by_cases h2 : j.1 = x ∧ wOf M1 M2 x j.2 = w
      · have hwpos : 0 < eta M1 M2 x w := eta_pos M1 M2 x w h1.2
        rw [if_pos ⟨h1.1, h2.1, h1.2, h2.2⟩, if_pos ⟨h1.1, h2.1, h1.2, h2.2⟩]
        exact cast_mul_cast_inv (eta M1 M2 x w) (Nat.ne_of_gt hwpos)
      · rw [if_neg (fun hc : i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧
          wOf M1 M2 x j.2 = w => h2 ⟨hc.2.1, hc.2.2.2⟩),
          if_neg (fun hc : i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧
          wOf M1 M2 x j.2 = w => h2 ⟨hc.2.1, hc.2.2.2⟩), mul_zero]
    · rw [if_neg (fun hc : i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧
        wOf M1 M2 x j.2 = w => h1 ⟨hc.1, hc.2.2.1⟩),
        if_neg (fun hc : i.1 = x ∧ j.1 = x ∧ wOf M1 M2 x i.2 = w ∧
        wOf M1 M2 x j.2 = w => h1 ⟨hc.1, hc.2.2.1⟩), mul_zero]
  rw [avgState_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.sum_apply, hentry]
  by_cases hij : i.1 = j.1
  · rcases eq_or_ne (wOf M1 M2 i.1 i.2) (wOf M1 M2 j.1 j.2) with hw | hw
    · have hC : i.1 = i.1 ∧ wOf M1 M2 i.1 i.2 = wOf M1 M2 i.1 j.2 :=
        ⟨rfl, hw.trans (congrArg (fun x => wOf M1 M2 x j.2) hij).symm⟩
      rw [quad_indicator_sum_dep i.1 j.1 (fun x => wOf M1 M2 x i.2) (fun x => wOf M1 M2 x j.2),
        ← hij, if_pos hC, if_pos hC, mul_one]
    · rw [quad_indicator_sum_dep i.1 j.1 (fun x => wOf M1 M2 x i.2) (fun x => wOf M1 M2 x j.2),
        if_neg (fun hc : i.1 = j.1 ∧ wOf M1 M2 i.1 i.2 = wOf M1 M2 j.1 j.2 => hw hc.2),
        if_neg (by
          intro hc
          exact hw (hc.2.trans (congrArg (fun x => wOf M1 M2 x j.2) hij))),
        mul_zero]
  · rw [quad_indicator_sum_dep i.1 j.1 (fun x => wOf M1 M2 x i.2) (fun x => wOf M1 M2 x j.2),
      if_neg (fun hc : i.1 = j.1 ∧ wOf M1 M2 i.1 i.2 = wOf M1 M2 j.1 j.2 => hij hc.1),
      if_neg (fun hc : i.1 = j.1 ∧ wOf M1 M2 i.1 i.2 = wOf M1 M2 i.1 j.2 => hij hc.1),
      mul_zero]

/-! ## 5. ③ 成功率公式（def）与 ④ d-无关引理 -/

/-- ③ 单个 (x, w) 的 `√η_w^{x}`。 -/
def sqrtEta {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x w : ZMod q1 × ZMod q2) : ℝ := Real.sqrt ((eta M1 M2 x w : ℕ) : ℝ)

/-- ③ 单个 x-块的 `∑_w √η_w^{x}`。 -/
def sqrtSum {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x : ZMod q1 × ZMod q2) : ℝ := ∑ w : ZMod q1 × ZMod q2, sqrtEta M1 M2 x w

/-- ③ **Theorem 40′ 成功率公式**（RHS）：
`P_succ = (1/(q₁q₂)²·m_t)·∑_{x ∈ Q} (∑_{w : η_w > 0} √η_w^{x})²`
（η_w = 0 的项由 √0 = 0 自动不计入）。 -/
def psuccFormula {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) : ℝ :=
  ((((q1 * q2) ^ 2 * m : ℕ) : ℝ)⁻¹) *
    ∑ x : ZMod q1 × ZMod q2, (sqrtSum M1 M2 x) ^ 2

/-- ④ 逐假设成功率的相位显式编码（tr(E_d σ_d) 的展开，R2 笔记 §6 证明）：
`χ_d(w−v)·conj(χ_d(w−v))·√(η_w η_v)` 逐项求和。 -/
def perHypPhase {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (d : ZMod q1 × ZMod q2) : ℝ :=
  ((((q1 * q2) ^ 2 * m : ℕ) : ℝ)⁻¹) *
    ∑ x : ZMod q1 × ZMod q2, ∑ w : ZMod q1 × ZMod q2, ∑ v : ZMod q1 × ZMod q2,
      (pairing c1 c2 d (w - v) * conj (pairing c1 c2 d (w - v))).re *
        Real.sqrt (((eta M1 M2 x w : ℕ) * (eta M1 M2 x v : ℕ) : ℕ) : ℝ)

/-- **④ Theorem 40′**：逐假设成功率等于 d-无关的公式
（相位 `χ_d(w−v)·conj(χ_d(w−v)) = χ_d(0) = 1` 成对相消，
`∑_{w,v} √(η_w η_v) = (∑_w √η_w)²`）。 -/
theorem theorem40 {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [_nonzeroM : NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (d : ZMod q1 × ZMod q2) :
    perHypPhase c1 c2 M1 M2 d = psuccFormula M1 M2 := by
  have hx : ∀ x : ZMod q1 × ZMod q2,
      (∑ w : ZMod q1 × ZMod q2, ∑ v : ZMod q1 × ZMod q2,
        (pairing c1 c2 d (w - v) * conj (pairing c1 c2 d (w - v))).re *
          Real.sqrt (((eta M1 M2 x w : ℕ) * (eta M1 M2 x v : ℕ) : ℕ) : ℝ))
      = (sqrtSum M1 M2 x) ^ 2 := by
    intro x
    have h2 : ∀ w : ZMod q1 × ZMod q2,
        (∑ v : ZMod q1 × ZMod q2,
          (pairing c1 c2 d (w - v) * conj (pairing c1 c2 d (w - v))).re *
            Real.sqrt (((eta M1 M2 x w : ℕ) * (eta M1 M2 x v : ℕ) : ℕ) : ℝ))
        = Real.sqrt ((eta M1 M2 x w : ℕ) : ℝ) * (sqrtSum M1 M2 x) := by
      intro w
      rw [sqrtSum, Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl
        (fun (v : ZMod q1 × ZMod q2) (_ : v ∈ Finset.univ) => ?_)
      rw [show pairing c1 c2 d (w - v) * conj (pairing c1 c2 d (w - v)) = (1 : ℂ)
          from pairing_mul_conj_self c1 c2 d (w - v), Complex.one_re, one_mul,
        Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
      simp only [sqrtEta]
    rw [Finset.sum_congr (M := ℝ) rfl (fun w (_ : w ∈ Finset.univ) => h2 w),
      ← Finset.sum_mul, sqrtSum, pow_two]
    exact mul_comm (∑ w : ZMod q1 × ZMod q2, sqrtEta M1 M2 x w) (sqrtSum M1 M2 x)
  rw [perHypPhase, psuccFormula]
  congr 1
  refine Finset.sum_congr (M := ℝ) rfl
    (fun (x : ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) => hx x)

/-- Theorem 40′ 的陈述打包（谓词形式）。 -/
def Theorem40_statement {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) : Prop :=
  ∀ d : ZMod q1 × ZMod q2, perHypPhase c1 c2 M1 M2 d = psuccFormula M1 M2

theorem theorem40' {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) :
    Theorem40_statement c1 c2 M1 M2 := fun d => theorem40 c1 c2 M1 M2 d

/-- **④ d-无关引理**：逐假设成功率与假设 d 无关
（Theorem 40′「且与 d 无关」）。 -/
theorem perHypPhase_d_independent {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (d d' : ZMod q1 × ZMod q2) :
    perHypPhase c1 c2 M1 M2 d = perHypPhase c1 c2 M1 M2 d' := by
  rw [theorem40 c1 c2 M1 M2 d, theorem40 c1 c2 M1 M2 d']

/-! ## 6. ⑤ Proposition 41′ 下界（陈述 + 块内单射情形的显式计算） -/

/-- ⑤ Prop 41′ 下界：`φ(q₁)·φ(q₂)·p / (q₁q₂)²`。 -/
def Prop41_bound (q1 q2 : ℕ) (p : ℕ) : ℝ :=
  ((Nat.totient q1 * Nat.totient q2 * p : ℕ) : ℝ) / (((q1 * q2) ^ 2 : ℕ) : ℝ)

/-- ⑤ **Proposition 41′**（仅陈述，不证）：设存在非平凡分量（ν_{t,i} ≠ 1 某个 i），
则 `P_succ ≥ φ(q₁)φ(q₂)p/(q₁q₂)²`。完整证明需引理 C1（逐分量块内单射）、
C2（联合单射，只需一个非平凡分量）、C3（计数 + √η ≥ η/√L_t 权重不等式），
留待后续轮次。 -/
def Prop41_statement {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (p : ℕ) : Prop :=
  psuccFormula M1 M2 ≥ Prop41_bound q1 q2 p

/-- ⑤ 可做部分：块内单射时每个重数 η_w^{x} ≤ 1。 -/
lemma eta_le_one_of_injective {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x : ZMod q1 × ZMod q2) (hinj : Function.Injective (wOf M1 M2 x))
    (w : ZMod q1 × ZMod q2) :
    eta M1 M2 x w ≤ 1 := by
  refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hinj (ha.trans hb.symm)

/-- ⑤ 可做部分：η ≤ 1 时 √η = η。 -/
lemma sqrtEta_eq_cast {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x w : ZMod q1 × ZMod q2) (h : eta M1 M2 x w ≤ 1) :
    sqrtEta M1 M2 x w = ((eta M1 M2 x w : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos (eta M1 M2 x w) with h0 | h0
  · rw [sqrtEta, h0, Nat.cast_zero, Real.sqrt_zero]
  · have h1 : eta M1 M2 x w = 1 := Nat.le_antisymm h (Nat.succ_le_of_lt h0)
    rw [sqrtEta, h1, Nat.cast_one, Real.sqrt_one]

/-- ⑤ 可做部分：∑_w η_w^{x} = m_t（每个 b 恰属一个 S_w）。 -/
lemma sum_eta_eq_card {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [_nonzeroM : NeZero m]
    (M1 : Fin m → ZMod q1)
    (M2 : Fin m → ZMod q2) (x : ZMod q1 × ZMod q2) :
    (∑ w : ZMod q1 × ZMod q2, eta M1 M2 x w) = m := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (ZMod q1 × ZMod q2))) (g := wOf M1 M2 x)
  simp at h
  simpa [eta] using h

/-- ⑤ **块内单射情形的显式计算**：`b ↦ w(b)` 单射时每个 η_w ∈ {0,1}，
故 `(∑_w √η_w)² = m_t²`（「√η 求和两边显式计算相等」）。 -/
lemma sqrtSum_sq_eq_of_injective {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m] (M1 : Fin m → ZMod q1)
    (M2 : Fin m → ZMod q2) (x : ZMod q1 × ZMod q2)
    (hinj : Function.Injective (wOf M1 M2 x)) :
    (sqrtSum M1 M2 x) ^ 2 = ((m * m : ℕ) : ℝ) := by
  rw [sqrtSum, Finset.sum_congr rfl (fun w (_ : w ∈ Finset.univ) =>
    sqrtEta_eq_cast M1 M2 x w (eta_le_one_of_injective M1 M2 x hinj w)),
    ← Nat.cast_sum, sum_eta_eq_card, Nat.cast_mul, pow_two]

/-- ⑤ **块内单射情形的成功率显式值**：`P_succ = m_t/(q₁q₂)`。 -/
lemma psuccFormula_eq_of_injective {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hinj : ∀ x : ZMod q1 × ZMod q2, Function.Injective (wOf M1 M2 x)) :
    psuccFormula M1 M2 = ((m : ℕ) : ℝ) / (((q1 * q2 : ℕ) : ℝ)) := by
  rw [psuccFormula, Finset.sum_congr rfl (fun x (_ : x ∈ Finset.univ) =>
    sqrtSum_sq_eq_of_injective M1 M2 x (hinj x)), Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_mul]
  have h1 : ((q1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q1)
  have h2 : ((q2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q2)
  have hm : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp
  push_cast
  ring

end G1T40
