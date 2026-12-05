/-
G21Pdigit.lean —— R26 / κ=p 的「p 元数字和」：区 II（ramified）的代数核。

本文（`routes/R26-pdigit-eta.md`）的两个承重事实：

  §2.3 引理 R26-1（幂零望远镜）：`(ν-1)² = 0 ⇒ (1+δ)^e = 1 + e·δ`，于是区 II 的
        「数字集」是等差数列，`Σ x_r (1+δ)^{e_r} = (Σ x_r) + δ·Σ e_r x_r`；
  §4.4 「两条模 p 的线性条件」：解数 = p^{n-rank}，即「线性同余系统的每个纤维基数」等于 |ker|。

本文件只形式化这两块的**计数内核**（不是算术实例化，也不含任何复杂度陈述）。

公理审计：`#print axioms` 逐条为 [propext, Classical.choice, Quot.sound]，无 sorryAx。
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

namespace Pdigit

/-! ### 1. 幂零望远镜（引理 R26-1） -/

variable {R : Type*} [CommRing R]

/-- δ² = 0 时 `(1+δ)^k = 1 + k·δ`。二项式中间项全部消失。 -/
theorem one_add_pow_of_sq_zero (δ : R) (h : δ * δ = 0) :
    ∀ k : ℕ, (1 + δ) ^ k = 1 + (k : R) * δ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hk : ((k : R) * δ) * δ = 0 := by rw [mul_assoc, h, mul_zero]
      rw [pow_succ, ih]
      calc (1 + (k : R) * δ) * (1 + δ)
          = 1 + (k : R) * δ + δ + ((k : R) * δ) * δ := by ring
        _ = 1 + ((k + 1 : ℕ) : R) * δ := by rw [hk]; push_cast; ring

/-- 区 II 的数字和：等差数列上的求和是**线性**的（引理 R26-1 的多项版）。 -/
theorem sum_ap_digits {ι : Type*} (s : Finset ι) (x : ι → R) (e : ι → ℕ) (δ : R)
    (h : δ * δ = 0) :
    ∑ i ∈ s, x i * (1 + δ) ^ (e i) = (∑ i ∈ s, x i) + δ * ∑ i ∈ s, (e i : R) * x i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_add_pow_of_sq_zero δ h (e i)]
  ring

/-! ### 2. 线性同余系统的纤维计数（定理 R26-A 的核心） -/

section Counting

variable {V β : Type*} [AddCommGroup V] [Fintype V]
  [AddCommGroup β] [Fintype β]

omit [Fintype V] [Fintype β] in
/-- 满射加同态的每个纤维与核等势（左平移给出双射）。 -/
theorem card_fiber_addHom (L : V →+ β) (hL : Function.Surjective L) (b : β) :
    Nat.card {v : V // L v = b} = Nat.card L.ker := by
  classical
  obtain ⟨v₀, hv₀⟩ := hL b
  let F : L.ker → {v : V // L v = b} := fun k =>
    ⟨v₀ + (k : V), by
      have hk : L (k : V) = 0 := k.2
      rw [map_add, hv₀, hk, add_zero]⟩
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ he
      have h : (v₀ + (k₁ : V)) = (v₀ + (k₂ : V)) := congrArg Subtype.val he
      exact Subtype.ext (add_left_cancel h)
    · rintro ⟨v, hv⟩
      have hmem : v - v₀ ∈ L.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, hv, hv₀, sub_self]
      refine ⟨⟨v - v₀, hmem⟩, ?_⟩
      apply Subtype.ext
      dsimp only [F]
      abel
  exact Nat.card_congr (Equiv.ofBijective F hbij).symm

omit [Fintype V] [Fintype β] in
/-- 核的基数 × 陪域基数 = 定义域基数（第一同构定理 + Lagrange）。 -/
theorem card_ker_addHom (L : V →+ β) (hL : Function.Surjective L) :
    Nat.card L.ker * Nat.card β = Nat.card V := by
  have h1 : Nat.card V = Nat.card (V ⧸ L.ker) * Nat.card L.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L.ker
  have h2 : Nat.card (V ⧸ L.ker) = Nat.card β :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective L hL).toEquiv
  rw [h1, h2, mul_comm]

end Counting

/-! ### 3. 两条模 p 的线性条件：解数 × p² = pⁿ（§4.4 / T5） -/

open scoped Classical in
/-- 两个线性型（线性映射到 `ZMod p × ZMod p`）给出的解集，其基数满足 `|fiber| · p² = pⁿ`。
这正是定理 R26-A 需要的「纤维 = q₂ⁿ / |S|」的 p 元版本。 -/
theorem card_linear_system_pair {p n : ℕ} [Fact p.Prime]
    (a₁ a₂ : Fin n → ZMod p)
    (hL : Function.Surjective fun e : Fin n → ZMod p =>
      (∑ i, a₁ i * e i, ∑ i, a₂ i * e i))
    (w : ZMod p × ZMod p) :
    Nat.card {e : Fin n → ZMod p //
        (∑ i, a₁ i * e i, ∑ i, a₂ i * e i) = w} * p ^ 2 = p ^ n := by
  classical
  let L : (Fin n → ZMod p) →+ (ZMod p × ZMod p) :=
    { toFun := fun e => (∑ i, a₁ i * e i, ∑ i, a₂ i * e i)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Prod.mk_add_mk] }
  have hL' : Function.Surjective L := hL
  have hV : Nat.card (Fin n → ZMod p) = p ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hβ : Nat.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
    ring
  have hker : Nat.card ↥L.ker * p ^ 2 = p ^ n := by
    have h := card_ker_addHom L hL'
    rwa [hβ, hV] at h
  change Nat.card {e : Fin n → ZMod p // L e = w} * p ^ 2 = p ^ n
  rw [card_fiber_addHom L hL' w, hker]

end Pdigit
