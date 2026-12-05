/-
G15AbarSpectrum.lean —— R18 的 Lean 侧：**谱 = 对计数** 的计数核（零 sorry）

对应 `routes/R18-abar-spectrum.md`。本文件只机检**计数**这一层：对计数
`N(m,L) = #{(b,b') ∈ [0,m)² : b ≡ b' (mod L)}` 的闭式，以及由此得到的普适半界。
从 `u` 到 `L(u)` 的归约（需要特征标正交性，R16-B1 的同一装置）不在本文件内 —— 见文档 §7 的诚实边界。

  * 引理 R18-A1（望远镜恒等式 `M^(b) - M^(b') = ν^b' M^(b-b')`）：`G_succ`、`G_add`、`G_sub`
  * 引理 R18-A4（对计数 = 逐点纤维基数之和）：`collPairs_eq_sum_fib`
  * 引理 R18-A5（纤维基数闭式）：`fib_card`
  * 引理 R18-A6（残差计数）：`count_lt_mod`
  * 定理 R18-B（对计数闭式）：`collPairs_closed`
  * 推论 R18-B1（`L ∣ m` ⟹ `ρ = 1/L`）：`collPairs_dvd`
  * 定理 R18-C（普适半界，`L ≥ 2`）：`two_mul_collPairs_le`
  * 推论 R18-C1（`ρ_u ≤ 1/2 + 1/(2m²)`）：`two_mul_le_of_closed`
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

namespace G15AbarSpectrum

open Finset

/-! ## 0. 望远镜恒等式（几何级数结构）

`G ν c = 1 + ν + ⋯ + ν^(c-1)`。核心恒等式：
`G ν b - G ν b' = ν^b' · G ν (b - b')`（`b' ≤ b`）。
这正是 `M^(b) - M^(b') = ν^b' M^(b-b')`，也是 `u ∘ (M^(b) - M^(b')) = 0`
只依赖 `c = |b - b'|` 的原因。 -/

/-- 几何部分和 `G ν c = Σ_{j<c} ν^j`（整数版，避免模运算）。 -/
def G (ν : ℤ) (c : ℕ) : ℤ := ∑ j ∈ Finset.range c, ν ^ j

lemma G_succ (ν : ℤ) (n : ℕ) : G ν (n + 1) = G ν n + ν ^ n := by
  simp [G, Finset.sum_range_succ]

lemma G_add (ν : ℤ) (a k : ℕ) : G ν (a + k) = G ν a + ν ^ a * G ν k := by
  induction k with
  | zero => simp [G]
  | succ k ih =>
      have h1 : a + (k + 1) = a + k + 1 := by omega
      rw [h1, G_succ, ih, G_succ, pow_add]
      ring

/-- **引理 R18-A1**（望远镜）：`G ν c - G ν c' = ν^c' · G ν (c - c')`。 -/
theorem G_sub (ν : ℤ) {c c' : ℕ} (h : c' ≤ c) :
    G ν c - G ν c' = ν ^ c' * G ν (c - c') := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [G_add, Nat.add_sub_cancel_left]
  ring

/-! ## 1. 对计数

`fib m L j` = `{b < m : b % L = j}`；`collPairs m L` = 满足 `b ≡ b' (mod L)` 的对数。 -/

/-- 残差类纤维 `{b < m : b % L = j}`。 -/
def fib (m L j : ℕ) : Finset ℕ := (Finset.range m).filter (fun b => b % L = j)

/-- 对计数 `N(m,L) = #{(b,b') ∈ [0,m)² : b % L = b' % L}`。 -/
def collPairs (m L : ℕ) : ℕ :=
  ((Finset.range m).product (Finset.range m)).filter
    (fun p : ℕ × ℕ => p.1 % L = p.2 % L) |>.card

/-- **引理 R18-A4**：对计数 = 逐点纤维基数之和（先固定 `b`，数 `b'`）。 -/
theorem collPairs_eq_sum_fib (m L : ℕ) :
    collPairs m L = ∑ b ∈ Finset.range m, (fib m L (b % L)).card := by
  rw [collPairs, Finset.card_filter]
  rw [show (Finset.range m).product (Finset.range m) = (Finset.range m) ×ˢ (Finset.range m)
      from rfl, Finset.sum_product]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [fib, Finset.card_filter]
  refine Finset.sum_congr rfl ?_
  intro b' _
  by_cases h : b % L = b' % L
  · simp [h]
  · simp [h, Ne.symm h]

/-- **引理 R18-A5**（纤维基数闭式）：`j < L` 时
`#{b < m : b % L = j} = m / L + [j < m % L]`。
直接由 Mathlib 的 `Nat.count_modEq_card` 得到。 -/
theorem fib_card (m L j : ℕ) (hL : 0 < L) (hj : j < L) :
    (fib m L j).card = m / L + (if j < m % L then 1 else 0) := by
  have h1 : fib m L j = (Finset.range m).filter (fun b => b ≡ j [MOD L]) := by
    rw [fib]
    apply Finset.filter_congr
    intro b _
    constructor
    · intro h; rw [Nat.ModEq, h, Nat.mod_eq_of_lt hj]
    · intro h
      rw [Nat.ModEq] at h
      rwa [Nat.mod_eq_of_lt hj] at h
  rw [h1, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card m hL j,
    Nat.mod_eq_of_lt hj]

/-- **引理 R18-A6**（残差计数）：`r ≤ m % L` 时
`#{b < m : b % L < r} = r * (m / L + 1)`。对 `r` 归纳，每一步加一个完整的残差类。 -/
theorem count_lt_mod (m L r : ℕ) (hL : 0 < L) (hr : r ≤ m % L) :
    ((Finset.range m).filter (fun b => b % L < r)).card = r * (m / L + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hr' : r ≤ m % L := le_trans (Nat.le_succ r) hr
      have ih' := ih hr'
      have hset : (Finset.range m).filter (fun b => b % L < r + 1)
          = (Finset.range m).filter (fun b => b % L < r)
            ∪ (Finset.range m).filter (fun b => b % L = r) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨h1, h⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by omega⟩
          · exact ⟨h1, by omega⟩
      have hdisj : Disjoint ((Finset.range m).filter (fun b => b % L < r))
          ((Finset.range m).filter (fun b => b % L = r)) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        simp only [Finset.mem_filter] at hb1 hb2
        omega
      have hrL : r < L := by have := Nat.mod_lt m hL; omega
      have hclass : ((Finset.range m).filter (fun b => b % L = r)).card = m / L + 1 := by
        have h2 : r < m % L := by omega
        rw [← fib, fib_card m L r hL hrL]
        simp [h2]
      rw [hset, Finset.card_union_of_disjoint hdisj, ih', hclass]
      ring

/-- **定理 R18-B**（对计数闭式）：`m = a·L + r`、`r < L` 时
`N(m,L) = r(a+1)² + (L-r)a²`。 -/
theorem collPairs_closed (m L a r : ℕ) (hL : 0 < L) (hr : r < L) (hm : m = a * L + r) :
    collPairs m L = r * (a + 1) ^ 2 + (L - r) * a ^ 2 := by
  have hdiv : m / L = a := by
    rw [hm, Nat.mul_comm a L, Nat.mul_add_div hL, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : m % L = r := by
    rw [hm, Nat.mul_comm a L, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have h1 : collPairs m L = ∑ b ∈ Finset.range m, (m / L + (if b % L < m % L then 1 else 0)) := by
    rw [collPairs_eq_sum_fib]
    refine Finset.sum_congr rfl ?_
    intro b _
    exact fib_card m L (b % L) hL (Nat.mod_lt b hL)
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.card_filter (fun x => x % L < m % L) (Finset.range m)]
  rw [count_lt_mod m L (m % L) hL le_rfl, hdiv, hmod]
  have hLr : r ≤ L := le_of_lt hr
  nlinarith [Nat.sub_add_cancel hLr]

/-- **推论 R18-B1**：`L ∣ m` ⟹ `L · N(m,L) = m²`（即 `ρ = 1/L`）。 -/
theorem collPairs_dvd (m L a : ℕ) (hL : 0 < L) (hm : m = a * L) :
    L * collPairs m L = m * m := by
  have h := collPairs_closed m L a 0 hL (by omega) (by rw [hm]; ring)
  have h2 : collPairs m L = L * a ^ 2 := by rw [h]; simp
  rw [h2, hm]
  ring

/-- **定理 R18-C**（普适半界）：`L ≥ 2` 时 `2·N(m,L) ≤ m² + 1`。 -/
theorem two_mul_collPairs_le (m L a r : ℕ) (hL : 2 ≤ L) (hr : r < L) (hm : m = a * L + r) :
    2 * collPairs m L ≤ m ^ 2 + 1 := by
  rw [collPairs_closed m L a r (by omega) hr hm]
  have hLr : r ≤ L := le_of_lt hr
  -- 关键恒等式：(L-2)(a²L + 2ar) + (r-1)² = m² + 1 - 2·(闭式)
  have key : ((L : ℤ) - 2) * ((a : ℤ) ^ 2 * L + 2 * a * r) + ((r : ℤ) - 1) ^ 2
      = ((a * L + r : ℕ) : ℤ) ^ 2 + 1
        - 2 * ((r * (a + 1) ^ 2 + (L - r) * a ^ 2 : ℕ) : ℤ) := by
    have hcast : ((L - r : ℕ) : ℤ) = (L : ℤ) - r := by
      rw [Nat.cast_sub hLr]
    push_cast [hcast]
    ring
  have h1 : (0 : ℤ) ≤ ((L : ℤ) - 2) * ((a : ℤ) ^ 2 * L + 2 * a * r) := by
    have h2 : (2 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
    have h3 : (0 : ℤ) ≤ (a : ℤ) ^ 2 * L + 2 * a * r := by positivity
    nlinarith
  have h2 : (0 : ℤ) ≤ ((r : ℤ) - 1) ^ 2 := sq_nonneg _
  have h3 : (0 : ℤ) ≤ ((a * L + r : ℕ) : ℤ) ^ 2 + 1
      - 2 * ((r * (a + 1) ^ 2 + (L - r) * a ^ 2 : ℕ) : ℤ) := by
    rw [← key]; linarith
  have h4 : (2 : ℤ) * ((r * (a + 1) ^ 2 + (L - r) * a ^ 2 : ℕ) : ℤ)
      ≤ ((a * L + r : ℕ) : ℤ) ^ 2 + 1 := by linarith
  have := h4
  rw [← hm] at this
  exact_mod_cast this

/-- **推论 R18-C1**（`ρ_u ≤ 1/2 + 1/(2m²)`）：`L ≥ 2`、`m` 为奇数时
`N(m,L)/m² ≤ 1/2 + 1/(2m²)`；`m` 为偶数时 `≤ 1/2`。
（本引理以 `F_m(2)` 的显式值陈述：`m = 2a` ⟹ `N = 2a²`；`m = 2a+1` ⟹ `N ≤ 2a²+2a+1`。） -/
theorem two_mul_le_of_closed (m L a r : ℕ) (hL : 2 ≤ L) (hr : r < L) (hm : m = a * L + r) :
    2 * (r * (a + 1) ^ 2 + (L - r) * a ^ 2) ≤ m ^ 2 + 1 := by
  have h := two_mul_collPairs_le m L a r hL hr hm
  rwa [collPairs_closed m L a r (by omega) hr hm] at h

end G15AbarSpectrum
