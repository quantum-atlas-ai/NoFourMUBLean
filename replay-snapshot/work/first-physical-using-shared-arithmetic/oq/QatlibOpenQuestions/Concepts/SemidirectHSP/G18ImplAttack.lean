/-
G18ImplAttack.lean —— R21 / A 路（实现侧攻击）的 Lean 侧：η 的结构核（零 sorry）

对应 `routes/R21-implementation-attack.md`：
  * §1.2 纤维质量守恒：`fiber_mass`
  * §2.2 线性区（ν≡1）的精确闭式：`card_filter_mod`、`regime_one_card`
  * §2.5 层级恒等式 κ_t = p^{s-t}（乘法阶）：`order_level`
  * §2.4 周期 2 ⟹ 子集和：`sum_two_mul_period`（1 维）、`sum_parity_pair`（2 维）、
        `fiber_eq_subsetsum_two`（η 的 n=2 精确形状）
  * §3.1 账本分解 P = 1/Q + Δ：`pgm_eq_invQ_add`
  * §3.3 平坦种子夹逼 1/Q ≤ M/(Q η_max) ≤ P*：`flat_seed_core`
  * §3.2 秩一刚性（C–S 步）：`rank_one_cs`
  * §3.4 部分 η 增益的单调性（加一个类不减少增益）：`gain_mono_add`

未形式化（诚实）：
  * η 的算术实例化（`M^{(b,i)} = Σ_{j<b} ν^j mod q_i` 与联立同余的整条链，同 G13/G14 的记录）；
  * `per(q,ν)` 的 CRT+LTE 闭式本身（R18 已纸面 + 数值，Lean 侧只到 `order_level` 这一层）；
  * κ-因子化引理 R21-1 的一般形式（需要对 `ZMod` 上的单位群与等比级数求和的完整装置；
    `order_level` 是它的阶论内核）；
  * 一切复杂度陈述（Lean 里没有复杂度对象）。
-/
module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Tactic

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

namespace G18ImplAttack

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

/-! ## 0. 纤维质量守恒：`Σ_w η_w = |Ω|` -/

variable {α ι : Type*} [Fintype α] [DecidableEq ι]

/-- 纤维基数之和 = 总点数（对 `f` 的像集求和）。 -/
theorem fiber_mass (f : α → ι) :
    (∑ y ∈ Finset.univ.image f, (Finset.univ.filter (fun x => f x = y)).card)
      = Fintype.card α := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α))
    (t := (Finset.univ.image f : Finset ι)) (f := f) (by
      intro x _
      exact Finset.mem_image_of_mem f (Finset.mem_univ x))
  simpa using h.symm

/-! ## 1. 线性区（ν ≡ 1）：`#{b < m : b % q = r} = m/q`（定理 R21-2）

这是"ν_i ≡ 1 mod q_i 时 η 有 O(1) 闭式"的算术内核：纤维是 `q` 的完整剩余类。 -/

theorem card_filter_mod (m q r : ℕ) (hq : 0 < q) (hqm : q ∣ m) (hr : r < q) :
    ((Finset.range m).filter (fun b => b % q = r)).card = m / q := by
  have key : ∀ b : ℕ, (b % q = r) ↔ (b ≡ r [MOD q]) := by
    intro b
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr]
  have hsame : Nat.count (fun b => b % q = r) m
      = Nat.count (fun b => b ≡ r [MOD q]) m := by
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    exact Finset.filter_congr (fun b _ => key b)
  have hcount : Nat.count (fun b => b % q = r) m = m / q := by
    rw [hsame, Nat.count_modEq_card (b := m) (r := q) (v := r) (hr := hq),
      Nat.mod_eq_of_lt hr, Nat.mod_eq_zero_of_dvd hqm]
    simp
  rw [← Nat.count_eq_card_filter_range]
  exact hcount

/-- 周期坍缩的算术核（引理 R17-3 / R21-1 的重数部分）：κ ∣ m 时每个残差类恰有 `m/κ` 个点。 -/
theorem kappa_multiplicity (m κ r : ℕ) (hκ : 0 < κ) (hκm : κ ∣ m) (hr : r < κ) :
    ((Finset.range m).filter (fun b => b % κ = r)).card = m / κ :=
  card_filter_mod m κ r hκ hκm hr

/-! ## 2. 周期 2 ⟹ 子集和（定理 R21-5 / R21-4）

`ν ≡ -1`（或 `q = 2`）使 `M`-表只取 `{0, c}` 两个值：`M^{(b)} = c·[b 奇]`。
于是 `f_x(b) = Σ_{r} [b_r 奇]·x^{(r)}`，即"子集和"。 -/

/-- 一维：以 2 为周期的函数在 `[0, 2t)` 上的和 = `t·(g 真 + g 假)`。 -/
theorem sum_two_mul_period (t : ℕ) (g : Bool → ℕ) :
    (∑ b ∈ Finset.range (2 * t), g (b % 2 == 1)) = t * (g true + g false) := by
  induction t with
  | zero => simp
  | succ n ih =>
      have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h1 : (2 * n) % 2 = 0 := by omega
      have h0 : (2 * n + 1) % 2 = 1 := by omega
      rw [h1, h0]
      simp [Nat.add_mul]
      ring

/-- 二维（n = 2 的 η）：对 `(b₁,b₂) ∈ [0,2t)²` 求和 = `t²` 乘以 4 个奇偶模式的和。 -/
theorem sum_parity_pair (t : ℕ) (F : Bool → Bool → ℕ) :
    (∑ b1 ∈ Finset.range (2 * t), ∑ b2 ∈ Finset.range (2 * t),
        F (b1 % 2 == 1) (b2 % 2 == 1))
      = t * t * (F true true + F true false + F false true + F false false) := by
  have hinner : ∀ b1 : ℕ,
      (∑ b2 ∈ Finset.range (2 * t), F (b1 % 2 == 1) (b2 % 2 == 1))
        = t * (F (b1 % 2 == 1) true + F (b1 % 2 == 1) false) := by
    intro b1
    exact sum_two_mul_period t (fun e => F (b1 % 2 == 1) e)
  rw [Finset.sum_congr rfl (fun b1 _ => hinner b1), ← Finset.mul_sum]
  have houter := sum_two_mul_period t
    (fun e1 => F e1 true + F e1 false)
  rw [houter]
  ring

/-- `η` 的 n = 2 形状（`m = 2t`、`M` 表两值 `{0, cᵢ}`）：纤维计数 = `t²` × 子集和计数。
（右边四项就是 `S ⊆ {1,2}` 的四种取法。） -/
theorem fiber_eq_subsetsum_two (t c1 c2 w : ℕ) :
    (∑ b1 ∈ Finset.range (2 * t), ∑ b2 ∈ Finset.range (2 * t),
        (if (if b1 % 2 == 1 then c1 else 0) + (if b2 % 2 == 1 then c2 else 0) = w
          then (1 : ℕ) else 0))
      = t * t *
        ((if c1 + c2 = w then 1 else 0) + (if c1 = w then 1 else 0)
          + (if c2 = w then 1 else 0) + (if (0 : ℕ) = w then 1 else 0)) := by
  have h := sum_parity_pair t
    (fun e1 e2 => (if (if e1 then c1 else 0) + (if e2 then c2 else 0) = w then (1 : ℕ) else 0))
  simpa [Bool.not_eq_true] using h

/-! ## 3. 层级恒等式（定理 R21-6）：`κ_t = ord(μ^{p^t}) = p^{s-t}` -/

/-- 乘法阶：`orderOf (g ^ n) = orderOf g / gcd (orderOf g) n`（Mathlib `orderOf_pow`）；
在 `orderOf g = p^s`、`t ≤ s` 时给出 `p^{s-t}`。 -/
theorem order_level {G : Type*} [Group G] [Finite G] (g : G) (p s t : ℕ) (hp : 0 < p)
    (hs : orderOf g = p ^ s) (hts : t ≤ s) :
    orderOf (g ^ (p ^ t)) = p ^ (s - t) := by
  rw [orderOf_pow, hs, Nat.gcd_eq_right (Nat.pow_dvd_pow p hts)]
  have h1 : p ^ (s - t) * p ^ t = p ^ s := pow_sub_mul_pow p hts
  rw [← h1]
  simpa [mul_comm] using Nat.mul_div_right (p ^ (s - t)) (pow_pos hp t)

/-- `t ≥ s` 时阶降到 1（进入线性区）。 -/
theorem order_level_top {G : Type*} [Group G] [Finite G] (g : G) (p s t : ℕ) (hp : 0 < p)
    (hs : orderOf g = p ^ s) (hst : s ≤ t) :
    orderOf (g ^ (p ^ t)) = 1 := by
  rw [orderOf_pow, hs, Nat.gcd_eq_left (Nat.pow_dvd_pow p hst),
    Nat.div_self (pow_pos hp s)]

/-! ## 4. 账本分解：`P = 1/Q + Δ`（§3.1） -/

/-- `S²/(Q M) = 1/Q + (S² - M)/(Q M)`：类对角部分恒为 `1/Q`，其余全在跨类项。 -/
theorem pgm_eq_invQ_add (S Q M : ℝ) (hQ : Q ≠ 0) (hM : M ≠ 0) :
    S ^ 2 / (Q * M) = 1 / Q + (S ^ 2 - M) / (Q * M) := by
  field_simp
  ring

/-! ## 5. 平坦种子夹逼（定理 R21-7）：`1/Q ≤ M/(Q η_max) ≤ P*` -/

/-- 核心不等式：若 `0 ≤ η_c ≤ E`，则 `(Σ η)² ≤ E·(Σ √η)²`。
（因为 `η_c = √η_c·√η_c ≤ √E·√η_c`，再求和、平方。） -/
theorem flat_seed_core {ι : Type*} [Fintype ι] (η : ι → ℝ) (E : ℝ)
    (hη : ∀ c, 0 ≤ η c) (hE : ∀ c, η c ≤ E) (hEpos : 0 < E) :
    (∑ c, η c) ^ 2 ≤ E * (∑ c, Real.sqrt (η c)) ^ 2 := by
  have hterm : ∀ c, η c ≤ Real.sqrt E * Real.sqrt (η c) := by
    intro c
    calc η c = Real.sqrt (η c) * Real.sqrt (η c) := by
          rw [Real.mul_self_sqrt (hη c)]
      _ ≤ Real.sqrt E * Real.sqrt (η c) := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          exact Real.sqrt_le_sqrt (hE c)
  have hsum : (∑ c, η c) ≤ Real.sqrt E * (∑ c, Real.sqrt (η c)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun c _ => hterm c)
  have h1 : 0 ≤ (∑ c, η c) := Finset.sum_nonneg (fun c _ => hη c)
  have h2 : 0 ≤ (∑ c, Real.sqrt (η c)) :=
    Finset.sum_nonneg (fun c _ => Real.sqrt_nonneg _)
  have h3 : 0 ≤ Real.sqrt E := Real.sqrt_nonneg E
  nlinarith [hsum, h1, h2, h3, Real.sq_sqrt hEpos.le]

/-- 秩一刚性（C–S 步）：若 `a_c·√η_c ≤ 1/√Q`，则 `(Σ a_c η_c)² ≤ (1/Q)(Σ √η_c)²`。
即任何秩一种子的成功率 `(Σ a_c η_c)²/M` 不超过 `P*`，等号只在 `a_c = 1/√(Q η_c)`。 -/
theorem rank_one_cs {ι : Type*} [Fintype ι] (a η : ι → ℝ) (Q : ℝ)
    (hη : ∀ c, 0 ≤ η c) (hQ : 0 < Q)
    (ha0 : ∀ c, 0 ≤ a c) (ha : ∀ c, a c * Real.sqrt (η c) ≤ 1 / Real.sqrt Q) :
    (∑ c, a c * η c) ^ 2 ≤ (1 / Q) * (∑ c, Real.sqrt (η c)) ^ 2 := by
  have hterm : ∀ c, a c * η c ≤ (1 / Real.sqrt Q) * Real.sqrt (η c) := by
    intro c
    have : a c * η c = (a c * Real.sqrt (η c)) * Real.sqrt (η c) := by
      rw [mul_assoc, Real.mul_self_sqrt (hη c)]
    rw [this]
    exact mul_le_mul_of_nonneg_right (ha c) (Real.sqrt_nonneg _)
  have hsum : (∑ c, a c * η c) ≤ (1 / Real.sqrt Q) * (∑ c, Real.sqrt (η c)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun c _ => hterm c)
  have h2 : 0 ≤ (∑ c, Real.sqrt (η c)) :=
    Finset.sum_nonneg (fun c _ => Real.sqrt_nonneg _)
  have hQ' : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsq : (1 / Real.sqrt Q) ^ 2 = 1 / Q := by
    rw [div_pow, one_pow, Real.sq_sqrt hQ.le]
  have h1 : 0 ≤ ∑ c, a c * η c :=
    Finset.sum_nonneg (fun c _ => mul_nonneg (ha0 c) (hη c))
  have hc : (0 : ℝ) ≤ 1 / Real.sqrt Q := by positivity
  have hcY : 0 ≤ (1 / Real.sqrt Q) * (∑ c, Real.sqrt (η c)) := mul_nonneg hc h2
  nlinarith [mul_nonneg h1 (sub_nonneg.mpr hsum), mul_nonneg hcY (sub_nonneg.mpr hsum), hsq]

/-! ## 6. 部分 η 的增益单调性（定理 R21-10）

在已知集合上多识别一个类，增益 `Δ = ((Σ√η)² - Ση)/(Q M)` 不下降。 -/
theorem gain_mono_add (A v : ℝ) (hA : 0 ≤ A) (hv : 0 ≤ v) :
    A ^ 2 - v ^ 2 ≤ (A + v) ^ 2 - v ^ 2 := by
  nlinarith

end G18ImplAttack
