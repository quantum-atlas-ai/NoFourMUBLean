/-
G25Region2.lean —— R29 / 区 II（ramified）：ā 的闭式，以及「换外衣」的计数内核。

对应 `routes/R29-pdigit-region2.md`：

  §2  问题 1：`η` 均匀**不**蕴含 `ρ_u = 1`。ρ_u 是 M-表**碰撞结构**的泛函，与 η 无关。
      区 II 里 ρ_u = F_m(L(u))，L(u) = lcm(per d₁, per d₂)，per(d) = d（标准族），
      故 ā = F_m(p) ≤ 1/2 + [m 奇]/(2m²) < 1。本文件形式化其中两个计数事实：
        (i) `two_mul_collPairs_le`：L ≥ 2 ⟹ 2·#碰撞 ≤ m² + 1（即 F_m(L) ≤ 1/2 + 1/(2m²)）；
        (ii) `collisions_lt_sq`：m ≥ 2、L ≥ 2 ⟹ #碰撞 < m²，即 ρ < 1（ā ≠ 1）。
  §3  问题 2：区 II 的 η 在 (H) q₂ | m 下与阿贝尔层（ν ≡ 1）**是同一张表**——
      因为 M 是 Z/q₂ 的双射，逐坐标重标号不改变纤维计数。本文件形式化这个重标号内核：
        `card_fiber_comp_bijective`（单坐标）与 `card_fiber_comp_bijective_pi`（n 副本）。

本文件只形式化**计数内核**；不形式化 per 的 CRT+LTE 闭式（R18-A3）、
不含算术实例化（M^{(b)} = Σ_{j<b} ν^j、q₂ | m 的重数），也不含任何复杂度陈述。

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

namespace Region2

/-! ### 1. 重标号不变性（§3：区 II 与阿贝尔层是同一张 η 表） -/

section Relabel

variable {α β : Type*}

/-- 坐标置换 `π` 不改变纤维基数：`#f⁻¹(w) = #(f∘π)⁻¹(w)`。
（区 II 的 `M` 是 `ZMod q` 的**双射**，故替换 `b ↦ M b` 后 η 逐点不变。） -/
def fiberEquiv (π : α ≃ α) (f : α → β) (w : β) :
    {b : α // f (π b) = w} ≃ {b : α // f b = w} where
  toFun x := ⟨π x.1, x.2⟩
  invFun x := ⟨π.symm x.1, by rw [Equiv.apply_symm_apply]; exact x.2⟩
  left_inv x := by simp
  right_inv x := by simp

theorem card_fiber_comp_bijective (π : α ≃ α) (f : α → β) (w : β) :
    Nat.card {b : α // f (π b) = w} = Nat.card {b : α // f b = w} :=
  Nat.card_congr (fiberEquiv π f w)

/-- n 副本版：逐坐标施加同一个双射 `π`，纤维基数不变。
这就是 R29 §3 的「换外衣」引理的计数内核。 -/
def fiberEquivPi {n : ℕ} (π : α ≃ α) (f : (Fin n → α) → β) (w : β) :
    {v : Fin n → α // f (fun i => π (v i)) = w} ≃ {v : Fin n → α // f v = w} where
  toFun x := ⟨fun i => π (x.1 i), x.2⟩
  invFun x := ⟨fun i => π.symm (x.1 i), by
    have h : (fun i => π (π.symm (x.1 i))) = x.1 := by
      funext i; exact Equiv.apply_symm_apply π (x.1 i)
    rw [h]; exact x.2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp
  right_inv x := by
    apply Subtype.ext
    funext i
    simp

theorem card_fiber_comp_bijective_pi {n : ℕ} (π : α ≃ α)
    (f : (Fin n → α) → β) (w : β) :
    Nat.card {v : Fin n → α // f (fun i => π (v i)) = w}
      = Nat.card {v : Fin n → α // f v = w} :=
  Nat.card_congr (fiberEquivPi π f w)

end Relabel

/-! ### 2. ā 的界（§2：ā = F_m(L) ≤ 1/2 + 1/(2m²) < 1） -/

/-- **碰撞对计数**（R18-B 的 `F_m` 的分子）：`m = a·L + r` 时
`C = r(a+1)² + (L-r)a²`，而 `ρ = C/m²`。 -/
def collCount (m L : ℕ) : ℕ :=
  (m % L) * (m / L + 1) ^ 2 + (L - m % L) * (m / L) ^ 2

/-- 商余形式的闭式：`m = aL + r`、`r < L` ⟹ `C = r(a+1)² + (L−r)a²`。 -/
theorem collCount_eq (m L a r : ℕ) (hm : m = a * L + r) (hr : r < L) :
    collCount m L = r * (a + 1) ^ 2 + (L - r) * a ^ 2 := by
  have hL0 : 0 < L := lt_of_le_of_lt (Nat.zero_le r) hr
  have h1 : m % L = r := by
    rw [hm, Nat.add_comm (a * L) r, Nat.mul_comm a L, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hr]
  have h2 : m / L = a := by
    rw [hm, Nat.add_comm (a * L) r, Nat.mul_comm a L,
      Nat.add_mul_div_left r a hL0, Nat.div_eq_of_lt hr, Nat.zero_add]
  unfold collCount
  rw [h1, h2]

/-- 整数核：`m = aL + r` 时的恒等式（R18 §4.1 的证明）
`2C = m² + 1 − [(L−2)(a²L + 2ar) + (r−1)²]`。 -/
theorem key_identity (m a r L : ℤ) (hm : m = a * L + r) :
    2 * (r * (a + 1) ^ 2 + (L - r) * a ^ 2)
      = m ^ 2 + 1 - ((L - 2) * (a ^ 2 * L + 2 * a * r) + (r - 1) ^ 2) := by
  rw [hm]; ring

/-- 整数核的界：`a, r ≥ 0`、`L ≥ 2` ⟹ `2C ≤ m² + 1`。 -/
theorem key_bound (m a r L : ℤ) (hm : m = a * L + r) (hL : 2 ≤ L)
    (ha : 0 ≤ a) (hr : 0 ≤ r) :
    2 * (r * (a + 1) ^ 2 + (L - r) * a ^ 2) ≤ m ^ 2 + 1 := by
  rw [key_identity m a r L hm]
  have h1 : (0 : ℤ) ≤ (L - 2) * (a ^ 2 * L + 2 * a * r) := by
    refine mul_nonneg (by linarith) ?_
    nlinarith [sq_nonneg a]
  have h2 : (0 : ℤ) ≤ (r - 1) ^ 2 := sq_nonneg _
  linarith

/-- 商余版：`m = aL + r`、`r < L`、`L ≥ 2` ⟹ `2C ≤ m² + 1`。 -/
theorem two_mul_collPairs_le' (m L a r : ℕ) (hm : m = a * L + r) (hr : r < L)
    (hL : 2 ≤ L) : 2 * collCount m L ≤ m ^ 2 + 1 := by
  rw [collCount_eq m L a r hm hr]
  have hsub : (r : ℤ) ≤ (L : ℤ) := by exact_mod_cast le_of_lt hr
  have hmz : (m : ℤ) = (a : ℤ) * (L : ℤ) + (r : ℤ) := by
    rw [hm]; push_cast; ring
  have hgoal : ((2 * (r * (a + 1) ^ 2 + (L - r) * a ^ 2) : ℕ) : ℤ)
      ≤ ((m ^ 2 + 1 : ℕ) : ℤ) := by
    have hcast : ((2 * (r * (a + 1) ^ 2 + (L - r) * a ^ 2) : ℕ) : ℤ)
        = 2 * ((r : ℤ) * ((a : ℤ) + 1) ^ 2
            + ((L : ℤ) - (r : ℤ)) * (a : ℤ) ^ 2) := by
      push_cast [Nat.cast_sub (le_of_lt hr)]
      ring
    rw [hcast]
    push_cast
    have := key_bound (m : ℤ) (a : ℤ) (r : ℤ) (L : ℤ) hmz (by exact_mod_cast hL)
      (by positivity) (by positivity)
    linarith
  exact_mod_cast hgoal

/-- **定理（R18-D 的算术核）**：`L ≥ 2 ⟹ 2C ≤ m² + 1`，即 `ρ ≤ 1/2 + 1/(2m²)`。 -/
theorem two_mul_collPairs_le (m L : ℕ) (hL : 2 ≤ L) :
    2 * collCount m L ≤ m ^ 2 + 1 :=
  two_mul_collPairs_le' m L (m / L) (m % L)
    (by rw [Nat.mul_comm]; exact (Nat.div_add_mod m L).symm)
    (Nat.mod_lt _ (by omega)) hL

/-- **定理（ā ≠ 1）**：`m ≥ 2`、`L ≥ 2` ⟹ 碰撞对数 `< m²`，即 `ρ = C/m² < 1`。
（所以「η 均匀 ⟹ ρ_u = 1」这条推理链在第一步就断：正常的 M-表给 `ρ ≈ 1/L ≤ 1/2`。） -/
theorem collisions_lt_sq (m L : ℕ) (hm : 2 ≤ m) (hL : 2 ≤ L) :
    collCount m L < m ^ 2 := by
  have h := two_mul_collPairs_le m L hL
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  nlinarith

/-- `m` 偶、`L = 2` 的精确值：`C = m²/2`（即 `F_m(2) = 1/2`）。 -/
theorem collCount_two_even (a : ℕ) : collCount (2 * a) 2 = 2 * a ^ 2 := by
  rw [collCount_eq (2 * a) 2 a 0 (by ring) (by omega)]
  norm_num

/-- `L = 1` 退化：`C = m²`（ρ = 1，只在 `d = 1`、即 `u = 0` 时出现）。 -/
theorem collCount_one (m : ℕ) : collCount m 1 = m ^ 2 := by
  rw [collCount_eq m 1 m 0 (by ring) (by omega)]
  norm_num

end Region2

#print axioms Region2.card_fiber_comp_bijective
#print axioms Region2.card_fiber_comp_bijective_pi
#print axioms Region2.two_mul_collPairs_le
#print axioms Region2.collisions_lt_sq
#print axioms Region2.collCount_two_even
#print axioms Region2.collCount_one
