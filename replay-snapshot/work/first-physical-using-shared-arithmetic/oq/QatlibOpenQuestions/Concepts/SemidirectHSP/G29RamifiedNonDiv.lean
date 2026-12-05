/-
G29RamifiedNonDiv.lean —— R33 / 区 II 的 `q₂ ∤ m` 情形：计数内核。

对应 `routes/R33-ramified-nondiv.md`：

  §2   定理 R33-A（进位分裂）：`η` 在盒上按 `b = z + p^F·β` 分裂成「底位 z 的和」×「内层盒计数」。
       本文件形式化其中的**计数内核**（`fiber_split`）：任何 `f : α → β → γ` 的纤维基数
       等于「先固定底位、再数内层」之和。这正是把双射 `(z,β) ↦ b` 搬到纤维计数上的那一步。
  §2.1 引理 R33-0（Vandermonde 的 `C(·,2)` 特化）：`C(a+b,2) = C(a,2) + C(b,2) + a·b`
       （`choose_two_add`）——进位分裂里 `δ·C(z + p^F β, 2)` 的交叉项就靠它。
  §2.5 命题 R33-C（m=2 ⟹ #SubsetSum）：`M 0 = 0`、`M 1 = 1` 时
       `∑_r x_r·M(b_r) = ∑_{r : b_r = 1} x_r`（`sum_binary`）。
  §3.4 / §2.4 命题 R33-D（无层塌缩）：`k < a` ⟹ 每层的盒 `p^{k-j}` 严格小于该层模数 `p^{a-j}`
       （`box_lt_mod`）；deficit `a-k` 在 `(a,k) ↦ (a-F,k-F)` 下不变（`deficit_invariant`）。
  §4.2 定理 R33-G 的计数核心：`(∑_c √η_c)² ≤ (#支撑)·∑_c η_c`（`sum_sqrt_sq_le`），
       等号 ⟺ `η` 在支撑上常数（`Pstar_eq_of_const`）。

本文件只形式化**计数与算术内核**；不形式化 `per` 的 CRT+LTE 闭式（R18-A3 / G22），
不含 `M^{(b)} = Σ_{j<b} ν^j` 的算术实例化（R26 / G21），也不含任何复杂度陈述。

公理审计：文件末 `#print axioms` 逐条应为 [propext, Classical.choice, Quot.sound]，无 sorryAx。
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

open scoped BigOperators

namespace RamifiedNonDiv

/-! ### 1. 二项式恒等式（Vandermonde 的 `C(·,2)` 特化） -/

/-- Pascal 一步：`C(n+1,2) = C(n,2) + n`。 -/
theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  ring

/-- `C(a+b,2) = C(a,2) + C(b,2) + a·b`。
进位分裂里 `δ·C(z + p^F β, 2)` 的「交叉项 `δ·p^F·β·(2z−1)/2`」就由这一项给出。 -/
theorem choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, choose_two_succ, choose_two_succ, ih]
    ring

/-! ### 2. 纤维分裂（定理 R33-A 的计数内核） -/

section FiberSplit

variable {α β γ : Type*}

/-- 显式等价：`{p : α × β // f p.1 p.2 = c} ≃ Σ a, {b // f a b = c}`。
    这就是「按底位 `z` 分层数内层 `β`」的同构，纯组合事实，与 `M` 的具体形式无关。 -/
def fiberEquiv (f : α → β → γ) (c : γ) :
    (Σ a : α, {b : β // f a b = c}) ≃ {p : α × β // f p.1 p.2 = c} where
  toFun x := ⟨(x.1, x.2.1), x.2.2⟩
  invFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  left_inv x := by rcases x with ⟨a, b, h⟩; rfl
  right_inv p := by rcases p with ⟨⟨a, b⟩, h⟩; rfl

/-- **纤维分裂**：`#{p : α × β // f p.1 p.2 = c} = Σ_a #{b // f a b = c}`。 -/
theorem fiber_split [Fintype α] [Fintype β] [DecidableEq γ] (f : α → β → γ) (c : γ) :
    Fintype.card {p : α × β // f p.1 p.2 = c}
      = ∑ a : α, Fintype.card {b : β // f a b = c} := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (fiberEquiv f c).symm

end FiberSplit

/-! ### 3. `m = 2` 的 `η` 逐字是子集和（命题 R33-C / 定理 R29-C） -/

section Binary

variable {R : Type*} [CommSemiring R]

/-- **`m=2` ⟹ 子集和**：设 `M 0 = 0`、`M 1 = 1`（这正是 `M^{(b)} = b + C(b,2)δ` 在
    `b ∈ {0,1}` 上的值，因为 `C(1,2) = 0`）。则对 `b : Fin n → Fin 2`，
    `∑_r x_r·M(b_r) = ∑_{r : b_r = 1} x_r`。 -/
theorem sum_binary {n : ℕ} (x : Fin n → R) (M : ℕ → R)
    (h0 : M 0 = 0) (h1 : M 1 = 1) (b : Fin n → Fin 2) :
    ∑ r, x r * M (b r) = ∑ r ∈ (Finset.univ.filter fun r => b r = 1), x r := by
  have hterm : ∀ r : Fin n, x r * M (b r) = if b r = 1 then x r else 0 := by
    intro r
    have hb : (b r : ℕ) = 0 ∨ (b r : ℕ) = 1 := by
      have := (b r).isLt
      omega
    rcases hb with h | h
    · have hz : b r = 0 := Fin.ext (by simpa using h)
      simp [hz, h0]
    · have ho : b r = 1 := Fin.ext (by simpa using h)
      simp [ho, h1]
  simp only [hterm]
  rw [← Finset.sum_filter]

/-- 同一条式的「成员判定」形态：`m=2` 的纤维条件 ⟺ 子集和条件。 -/
theorem sum_binary_iff {n : ℕ} (x : Fin n → R) (M : ℕ → R)
    (h0 : M 0 = 0) (h1 : M 1 = 1) (b : Fin n → Fin 2) (w : R) :
    (∑ r, x r * M (b r) = w)
      ↔ (∑ r ∈ (Finset.univ.filter fun r => b r = 1), x r = w) := by
  rw [sum_binary x M h0 h1 b]

end Binary

/-! ### 4. 无层塌缩与 deficit 不变（命题 R33-D） -/

/-- **每层盒 < 该层模数**：`k < a`、`j ≤ k` ⟹ `p^{k-j} < p^{a-j}`。
    即 `q₂ ∤ m` 时进位链上没有任何一层退化回「整周期」（塌缩）。 -/
theorem box_lt_mod {p a k j : ℕ} (hp : 1 < p) (hk : k < a) (hj : j ≤ k) :
    p ^ (k - j) < p ^ (a - j) := by
  apply Nat.pow_lt_pow_right hp
  omega

/-- **deficit 不变**：递归 `(a, k) ↦ (a-F, k-F)`（每层消去 `F` 位）下 `a-k` 不变。 -/
theorem deficit_invariant {a k F : ℕ} (hF : F ≤ k) (_hF' : F ≤ a) :
    (a - F) - (k - F) = a - k := by
  omega

/-- 同一件事的乘法形态：`p^{a-j} = p^{a-k}·p^{k-j}`，
    即「模数 / 盒」的比值在每一层都相同（`= p^{deficit}`），故**每一层**的盒都短缺同一个因子。 -/
theorem ratio_invariant {p a k j : ℕ} (hj : j ≤ k) (hk : k ≤ a) :
    p ^ (a - j) = p ^ (a - k) * p ^ (k - j) := by
  rw [← Nat.pow_add]
  congr 1
  omega

/-- 塌缩的**充要**判据：第 `j` 层塌缩（盒 ≥ 模数）⟺ `k ≥ a`（与 `j` 无关）。
    这就是 `(H)` 的逐层含义。 -/
theorem collapse_iff {p a k j : ℕ} (hp : 1 < p) (hj : j ≤ k) (hk : k ≤ a) :
    p ^ (a - j) ≤ p ^ (k - j) ↔ a ≤ k := by
  constructor
  · intro h
    by_contra hlt
    have hlt' : k < a := by omega
    have hltm : k - j < a - j := by omega
    have := Nat.pow_lt_pow_right hp hltm
    omega
  · intro h
    have : a = k := le_antisymm h hk
    simp [this]

/-! ### 5. `P*` 的 Cauchy–Schwarz 上界（定理 R33-G 的计数核心） -/

section Pstar

/-- **`(∑ √η)² ≤ (#支撑)·(∑ η)`**（Cauchy–Schwarz，取 `f = √η`、`g = 1`）。
    在 `#支撑 = |S_x|`、`∑ η = m^n` 处即 `P*_1(x) ≤ |S_x|/Q`。 -/
theorem sum_sqrt_sq_le {ι : Type*} (s : Finset ι) (η : ι → ℕ) :
    (∑ i ∈ s, Real.sqrt (η i)) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (η i : ℝ) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) s
    (fun i => Real.sqrt (η i)) (fun _ => (1 : ℝ))
  have e1 : (∑ i ∈ s, Real.sqrt (η i) * 1) = ∑ i ∈ s, Real.sqrt (η i) := by simp
  have e2 : (∑ i ∈ s, Real.sqrt (η i) ^ 2) = ∑ i ∈ s, (η i : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have e3 : (∑ i ∈ s, (1 : ℝ) ^ 2) = (s.card : ℝ) := by simp
  rw [e1, e2, e3] at h
  simpa [mul_comm] using h

/-- 归一化：`Q, N > 0`、`∑ η ≤ N` ⟹ `(∑√η)²/(Q·N) ≤ |S|/Q`。 -/
theorem Pstar_le {ι : Type*} (s : Finset ι) (η : ι → ℕ) (Q N : ℝ)
    (hQ : 0 < Q) (hN : 0 < N) (hmass : (∑ i ∈ s, (η i : ℝ)) ≤ N) :
    (∑ i ∈ s, Real.sqrt (η i)) ^ 2 / (Q * N) ≤ (s.card : ℝ) / Q := by
  have hQN : (0 : ℝ) < Q * N := by positivity
  rw [div_le_iff₀ hQN]
  have h := sum_sqrt_sq_le s η
  have hcard : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have he : ((s.card : ℝ) / Q) * (Q * N) = (s.card : ℝ) * N := by
    field_simp
  rw [he]
  exact le_trans h (mul_le_mul_of_nonneg_left hmass hcard)

/-- 等号情形：`η` 在支撑上取常值 `N` 时 Cauchy–Schwarz 取等（即 `(H)` 下的均匀分布）。 -/
theorem Pstar_eq_of_const {ι : Type*} (s : Finset ι) (η : ι → ℕ) (N : ℕ)
    (hconst : ∀ i ∈ s, η i = N) :
    (∑ i ∈ s, Real.sqrt (η i)) ^ 2 = (s.card : ℝ) * ∑ i ∈ s, (η i : ℝ) := by
  have h1 : ∀ i ∈ s, Real.sqrt (η i) = Real.sqrt (N : ℝ) := by
    intro i hi
    rw [hconst i hi]
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg N)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun i hi => by rw [hconst i hi]), Finset.sum_const, nsmul_eq_mul]
  have hsq2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := by
    rw [pow_two]
    exact hsq
  rw [mul_pow, hsq2]
  ring

end Pstar

/-! ### 6. 公理审计 -/

#print axioms RamifiedNonDiv.choose_two_succ
#print axioms RamifiedNonDiv.choose_two_add
#print axioms RamifiedNonDiv.fiber_split
#print axioms RamifiedNonDiv.sum_binary
#print axioms RamifiedNonDiv.sum_binary_iff
#print axioms RamifiedNonDiv.box_lt_mod
#print axioms RamifiedNonDiv.deficit_invariant
#print axioms RamifiedNonDiv.ratio_invariant
#print axioms RamifiedNonDiv.collapse_iff
#print axioms RamifiedNonDiv.sum_sqrt_sq_le
#print axioms RamifiedNonDiv.Pstar_le
#print axioms RamifiedNonDiv.Pstar_eq_of_const

end RamifiedNonDiv
