/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# G2-R2 · 块对角非标量作用的形式化

对应任务 R2（题卡障碍：「不能把 H∩A 当自动正规」）。A 取两个循环分量的积
`A = Multiplicative (ZMod N1) × Multiplicative (ZMod N2)`，块对角作用
`φ_b = (μ1^b·x1, μ2^b·x2)`（μ1 ∈ (Z_{N1})ˣ、μ2 ∈ (Z_{N2})ˣ，b ∈ Z_2，
μi^2 = 1 时 φ 是 `Multiplicative (ZMod 2) →* MulAut A` 的同态）。

内容（全部无 sorry）：
1. ① 块作用建模：`blockMulAut`（Units 型标量作用的积）、`blockAction`
   （Z_2 → MulAut A 同态）与 `BlockSemidirectProduct`（SemidirectProduct 打包；
   依 R0 结论 Mathlib 的 `SemidirectProduct` 直接吃 `φ : G →* MulAut N`，
   不需要 `MulSemidirectAction` 实例）。
2. ② 正面定理：块积型子群 `S1 ×ˢ S2`（S1 ≤ 块1、S2 ≤ 块2）在块对角标量作用下
   不变（`∀ b, φ_b '' S ⊆ S`）——子群对 ℤ-幂（即标量乘）封闭。
3. ③ 反面例证（R2 核心反例）：μ1 = -1、μ2 = 1（N ≥ 3 型，具体取 N = 5）时，
   对角子群 `D = ⟨(1,1)⟩` 不变式失败：`φ_1(1,1) = (-1,1) ∉ D`——
   严格 ∉ 证明（⟨(g,g)⟩ ⊆ 「坐标相等」子群，而 (-1) ≠ 1）。
   即 H∩A 型子群并非自动正规。
4. ④ 正规性判据引理：
   - `invariant_iff_image_one`（一般判据：全 b 不变 ⟺ φ_1 不变，充要）；
   - `blockInvariant_iff_coordAction`（块版判据：全 b 不变 ⟺ 每元素
     (x1,x2)∈S 满足 (μ1·x1, μ2·x2)∈S，充要两侧都证）；
   - `invariant_diag_forces_coordEq`（比值型必要条件：对角子群 ⟨(g,g)⟩
     不变 ⟹ μ1·g = μ2·g，即标量比 μ1/μ2 必须保持元素的坐标比 1；
     反例 ③ 恰是 μ1·g = -g ≠ g = μ2·g 的情形）。
-/
module

public import Mathlib.Algebra.Ring.AddAut
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Tactic.Ring

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false

namespace G2R2

private theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  exact Fin.cases (Or.inl rfl) (fun i => Or.inr (by
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    rfl)) (a : Fin 2)

private theorem eq_ofAdd {α : Type*} (x : Multiplicative α) :
    ∃ y : α, x = Multiplicative.ofAdd y :=
  ⟨Multiplicative.toAdd x, rfl⟩

private theorem mult_zmod_two_cases (a : Multiplicative (ZMod 2)) :
    a = Multiplicative.ofAdd 0 ∨ a = Multiplicative.ofAdd 1 := by
  rcases zmod_two_cases (Multiplicative.toAdd a) with h | h
  · exact Or.inl (by rw [← ofAdd_toAdd a, h])
  · exact Or.inr (by rw [← ofAdd_toAdd a, h])

private def negUnit (N : ℕ) : (ZMod N)ˣ :=
  Units.mk (-1 : ZMod N) (-1) (by simp) (by simp)

private lemma coe_negUnit (N : ℕ) : (negUnit N : ZMod N) = -1 := rfl

/-! ## ① 块作用建模 -/

/-- A = 两个循环分量的积（加法群 `ZMod Ni` 经 `Multiplicative` 记号搬运）。 -/
abbrev BlockGroup (N1 N2 : ℕ) : Type :=
  Multiplicative (ZMod N1) × Multiplicative (ZMod N2)

/-- 块对角标量自同构：`(x1, x2) ↦ (μ1·x1, μ2·x2)`（μi 为环单位的乘法作用）。 -/
def blockMulAut {N1 N2 : ℕ} (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ) :
    MulAut (BlockGroup N1 N2) :=
  MulEquiv.prodCongr
    (AddEquiv.toMultiplicative (AddAut.mulLeft μ1))
    (AddEquiv.toMultiplicative (AddAut.mulLeft μ2))

@[simp] lemma blockMulAut_apply {N1 N2 : ℕ} (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ)
    (a1 : ZMod N1) (a2 : ZMod N2) :
    blockMulAut μ1 μ2 (Multiplicative.ofAdd a1, Multiplicative.ofAdd a2)
      = (Multiplicative.ofAdd ((μ1 : ZMod N1) * a1),
         Multiplicative.ofAdd ((μ2 : ZMod N2) * a2)) := rfl

/-- μi 为对合（μi·μi = 1）时块作用是对合。 -/
lemma blockMulAut_mul_self {N1 N2 : ℕ} (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ)
    (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1) :
    blockMulAut μ1 μ2 * blockMulAut μ1 μ2 = 1 := by
  have hpt : ∀ q : BlockGroup N1 N2,
      blockMulAut μ1 μ2 (blockMulAut μ1 μ2 q) = q := by
    intro q
    obtain ⟨q1, q2⟩ := q
    obtain ⟨a1, ha1⟩ := eq_ofAdd q1
    obtain ⟨a2, ha2⟩ := eq_ofAdd q2
    rw [ha1, ha2, blockMulAut_apply, blockMulAut_apply,
      ← mul_assoc, ← Units.val_mul, h1, Units.val_one, one_mul,
      ← mul_assoc, ← Units.val_mul, h2, Units.val_one, one_mul]
  refine MulEquiv.ext fun q => ?_
  have hcomp : (blockMulAut μ1 μ2 * blockMulAut μ1 μ2) q
      = blockMulAut μ1 μ2 (blockMulAut μ1 μ2 q) := rfl
  rw [hcomp, hpt q]
  rfl

/-- 对合自同构 `f`（f·f = 1）给出的 `Z_2 → MulAut A` 作用：
`b = 0` 恒等、`b = 1` 为 `f`（D_N 构造的推广）。 -/
def invActionFun {A : Type*} [Group A] (f : MulAut A) (b : Multiplicative (ZMod 2)) :
    MulAut A :=
  if Multiplicative.toAdd b = 0 then 1 else f

/-- `invActionFun` 打包为作用同态。 -/
def invAutAction {A : Type*} [Group A] (f : MulAut A) (hf : f * f = 1) :
    Multiplicative (ZMod 2) →* MulAut A where
  toFun := invActionFun f
  map_one' := by simp [invActionFun]
  map_mul' := by
    intro a b
    rcases mult_zmod_two_cases a with rfl | rfl <;>
      rcases mult_zmod_two_cases b with rfl | rfl
    · simp [invActionFun]
    · simp [invActionFun]
    · simp [invActionFun]
    · have hab : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)
          = Multiplicative.ofAdd 0 := by
        show Multiplicative.ofAdd ((1 : ZMod 2) + 1) = _
        rw [show ((1 : ZMod 2) + 1) = 0 from by decide]
      rw [hab]
      simp [invActionFun, hf]

lemma invAutAction_ofAdd_zero {A : Type*} [Group A] (f : MulAut A) (hf : f * f = 1) :
    invAutAction f hf (Multiplicative.ofAdd 0) = 1 := by
  show invActionFun f (Multiplicative.ofAdd 0) = 1
  exact if_pos rfl

lemma invAutAction_ofAdd_one {A : Type*} [Group A] (f : MulAut A) (hf : f * f = 1) :
    invAutAction f hf (Multiplicative.ofAdd 1) = f := by
  show invActionFun f (Multiplicative.ofAdd 1) = f
  exact if_neg one_ne_zero

/-- **块对角作用同态**：`φ_b = (μ1^b·x1, μ2^b·x2)`，前提 μ1² = μ2² = 1
（μ 取 ±1 型单位时成立；见 `negUnit_mul_self`）。 -/
def blockAction {N1 N2 : ℕ} (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ)
    (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1) :
    Multiplicative (ZMod 2) →* MulAut (BlockGroup N1 N2) :=
  invAutAction (blockMulAut μ1 μ2) (blockMulAut_mul_self μ1 μ2 h1 h2)

lemma blockAction_ofAdd_zero {N1 N2 : ℕ} (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ)
    (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1) :
    blockAction μ1 μ2 h1 h2 (Multiplicative.ofAdd 0) = 1 :=
  invAutAction_ofAdd_zero _ _

lemma blockAction_ofAdd_one_apply {N1 N2 : ℕ} (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ)
    (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1) (a1 : ZMod N1) (a2 : ZMod N2) :
    blockAction μ1 μ2 h1 h2 (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd a1, Multiplicative.ofAdd a2)
      = (Multiplicative.ofAdd ((μ1 : ZMod N1) * a1),
         Multiplicative.ofAdd ((μ2 : ZMod N2) * a2)) :=
  rfl

/-- `SemidirectProduct` 打包：块对角 HSP 的 `A ⋊_{φ} Z_2`
（依 R0 结论：Mathlib `SemidirectProduct` 直接吃作用同态，
无需 `MulSemidirectAction` 实例）。 -/
def BlockSemidirectProduct (N1 N2 : ℕ) (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ)
    (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1) : Type :=
  BlockGroup N1 N2 ⋊[blockAction μ1 μ2 h1 h2] (Multiplicative (ZMod 2))

lemma card_blockGroup (N1 N2 : ℕ) : Nat.card (BlockGroup N1 N2) = N1 * N2 := by
  rw [Nat.card_prod, ← Nat.card_congr (Multiplicative.ofAdd (α := ZMod N1)),
    ← Nat.card_congr (Multiplicative.ofAdd (α := ZMod N2)), Nat.card_zmod, Nat.card_zmod]

lemma card_blockSemidirectProduct (N1 N2 : ℕ) (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ)
    (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1) :
    Nat.card (BlockSemidirectProduct N1 N2 μ1 μ2 h1 h2) = 2 * (N1 * N2) := by
  show Nat.card (BlockGroup N1 N2 ⋊[blockAction μ1 μ2 h1 h2] (Multiplicative (ZMod 2)))
    = 2 * (N1 * N2)
  rw [SemidirectProduct.card, card_blockGroup,
    ← Nat.card_congr (Multiplicative.ofAdd (α := ZMod 2)), Nat.card_zmod]
  ring

/-! ## ② 正面定理：块积型子群不变 -/

/-- 循环分量的子群对环单位标量乘封闭：`x ∈ S ⟹ μ·x ∈ S`
（加法语言：子群对 ℤ-幂 / 标量乘封闭；μ·x = x 的 μ.val 代表元次幂）。 -/
lemma mulLeft_mem_of_subgroup {N : ℕ} [NeZero N] (μ : (ZMod N)ˣ)
    (S : Subgroup (Multiplicative (ZMod N))) {x : ZMod N}
    (hx : (Multiplicative.ofAdd x : Multiplicative (ZMod N)) ∈ S) :
    Multiplicative.ofAdd ((μ : ZMod N) * x) ∈ S := by
  have hpow : ∀ n : ℕ, (Multiplicative.ofAdd x : Multiplicative (ZMod N)) ^ n
      = Multiplicative.ofAdd (((n : ℕ) : ZMod N) * x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, ← ofAdd_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hround0 : ((μ.val.val : ℕ) : ZMod N) = (μ : ZMod N) := by
    apply ZMod.val_injective N
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt μ.val)]
  have hround : ((μ.val.val : ℕ) : ZMod N) * x = ((μ : ZMod N) * x) := by rw [hround0]
  rw [← hround, ← hpow (ZMod.val μ.val)]
  exact Subgroup.pow_mem S hx (ZMod.val μ.val)

/-- **② 正面定理**：块积型子群 `S1 ×ˢ S2`（S1 ≤ 块1、S2 ≤ 块2）在块对角
标量作用下不变：`∀ b, φ_b '' (S1 ×ˢ S2) ⊆ (S1 ×ˢ S2)`。 -/
theorem blockProd_invariant {N1 N2 : ℕ} [NeZero N1] [NeZero N2]
    (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ) (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1)
    (S1 : Subgroup (Multiplicative (ZMod N1))) (S2 : Subgroup (Multiplicative (ZMod N2))) :
    ∀ b : Multiplicative (ZMod 2),
      (blockAction μ1 μ2 h1 h2 b) '' (↑(Subgroup.prod S1 S2) : Set (BlockGroup N1 N2))
        ⊆ (↑(Subgroup.prod S1 S2) : Set (BlockGroup N1 N2)) := by
  intro b y hy
  rcases mult_zmod_two_cases b with rfl | rfl
  · rw [show (blockAction μ1 μ2 h1 h2 (Multiplicative.ofAdd 0)
        : MulAut (BlockGroup N1 N2)) = 1 from blockAction_ofAdd_zero μ1 μ2 h1 h2] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨x1, x2⟩ := x
    obtain ⟨a1, ha1⟩ := eq_ofAdd x1
    obtain ⟨a2, ha2⟩ := eq_ofAdd x2
    rw [ha1, ha2] at hx ⊢
    obtain ⟨hm1, hm2⟩ := Subgroup.mem_prod.mp hx
    rw [blockAction_ofAdd_one_apply]
    exact Subgroup.mem_prod.mpr
      ⟨mulLeft_mem_of_subgroup μ1 S1 hm1, mulLeft_mem_of_subgroup μ2 S2 hm2⟩

/-! ## ④ 正规性判据引理 -/

/-- **④ 一般判据**：`Z_2` 作用（任一同态 φ）下不变 ⟺ `φ_1` 不变
（b = 0 恒等；充要两侧都证）。 -/
theorem invariant_iff_image_one {A : Type*} [Group A]
    (φ : Multiplicative (ZMod 2) →* MulAut A) (S : Subgroup A) :
    (∀ b : Multiplicative (ZMod 2), (φ b) '' (S : Set A) ⊆ (S : Set A))
      ↔ ∀ x ∈ S, φ (Multiplicative.ofAdd 1) x ∈ S := by
  constructor
  · intro h x hx
    exact h (Multiplicative.ofAdd 1) (Set.mem_image_of_mem _ hx)
  · intro h b y hy
    rcases mult_zmod_two_cases b with rfl | rfl
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [ofAdd_zero, map_one]
      simpa using hx
    · obtain ⟨x, hx, rfl⟩ := hy
      exact h x hx

/-- **④ 块版判据（充要）**：子群 `S ≤ A` 在块对角作用 `{φ_b}` 下不变
⟺ S 的每元素 `(x1, x2)` 满足比值型保持 `(μ1·x1, μ2·x2) ∈ S`。 -/
theorem blockInvariant_iff_coordAction {N1 N2 : ℕ} [_nonzeroN1 : NeZero N1] [_nonzeroN2 : NeZero N2]
    (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ) (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1)
    (S : Subgroup (BlockGroup N1 N2)) :
    (∀ b : Multiplicative (ZMod 2),
        (blockAction μ1 μ2 h1 h2 b) '' (S : Set (BlockGroup N1 N2))
          ⊆ (S : Set (BlockGroup N1 N2)))
      ↔ ∀ x1 : ZMod N1, ∀ x2 : ZMod N2,
          (Multiplicative.ofAdd x1, Multiplicative.ofAdd x2) ∈ S →
          (Multiplicative.ofAdd ((μ1 : ZMod N1) * x1),
            Multiplicative.ofAdd ((μ2 : ZMod N2) * x2)) ∈ S := by
  constructor
  · intro h x1 x2 hx
    exact h (Multiplicative.ofAdd 1) (Set.mem_image_of_mem _ hx)
  · intro h b y hy
    rcases mult_zmod_two_cases b with rfl | rfl
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [ofAdd_zero, map_one]
      simpa using hx
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨x1, x2⟩ := x
      obtain ⟨a1, ha1⟩ := eq_ofAdd x1
      obtain ⟨a2, ha2⟩ := eq_ofAdd x2
      rw [ha1, ha2] at hx ⊢
      rw [blockAction_ofAdd_one_apply]
      exact h a1 a2 hx

/-! ## ③ 反面例证：对角子群在非标量块作用下不不变 -/

/-- 「坐标相等」对角子群：`{p | p.1 = p.2}`。 -/
def diagSubgroup (N : ℕ) : Subgroup (BlockGroup N N) where
  carrier := {p | p.1 = p.2}
  mul_mem' := by
    intro a b ha hb
    show a.1 * b.1 = a.2 * b.2
    rw [ha, hb]
  one_mem' := rfl
  inv_mem' := by
    intro a ha
    show a.1⁻¹ = a.2⁻¹
    rw [ha]

lemma mem_diagSubgroup {N : ℕ} (p : BlockGroup N N) (h : p.1 = p.2) :
    p ∈ diagSubgroup N := h

/-- 对角元素 `(g, g)`。 -/
def diagPair (N : ℕ) (g : ZMod N) : BlockGroup N N :=
  (Multiplicative.ofAdd g, Multiplicative.ofAdd g)

/-- 对角生成元 `(1, 1)`。 -/
def diagGen (N : ℕ) : BlockGroup N N :=
  diagPair N (1 : ZMod N)

/-- 任意对角元素 `(g, g)` 生成的循环子群 `⟨(g, g)⟩`。 -/
def diagDPow (N : ℕ) (g : ZMod N) : Subgroup (BlockGroup N N) :=
  Subgroup.zpowers (diagPair N g)

/-- `⟨(g, g)⟩ ≤ 「坐标相等」子群`（生成元坐标相等）。 -/
lemma diagDPow_le_diagSubgroup {N : ℕ} {g : ZMod N} :
    diagDPow N g ≤ diagSubgroup N :=
  Subgroup.zpowers_le.mpr (mem_diagSubgroup _ rfl)

/-- 反例用的「交换坐标」元素：`(-1·1, 1·1) = (-1, 1)`。 -/
def diagSwap (N : ℕ) : BlockGroup N N :=
  (Multiplicative.ofAdd ((-1 : ZMod N) * 1), Multiplicative.ofAdd ((1 : ZMod N) * 1))

/-- μ = -1 是对合。 -/
lemma negUnit_mul_self (N : ℕ) : (-1 : (ZMod N)ˣ) * (-1 : (ZMod N)ˣ) = 1 := by
  change negUnit N * negUnit N = 1
  apply Units.ext
  show (-1 : ZMod N) * (-1 : ZMod N) = 1
  ring

/-- 反例中的作用：μ1 = -1、μ2 = 1（即 R0b 的 dihedralAction 拆到两个块上）。 -/
abbrev negBlockAction (N : ℕ) : Multiplicative (ZMod 2) →* MulAut (BlockGroup N N) :=
  blockAction (-1 : (ZMod N)ˣ) (1 : (ZMod N)ˣ) (negUnit_mul_self N)
    (mul_one (1 : (ZMod N)ˣ))

/-- 反例关键计算：`φ_1(1,1) = (-1·1, 1·1)`。 -/
lemma diagSwap_image (N : ℕ) :
    negBlockAction N (Multiplicative.ofAdd 1) (diagGen N) = diagSwap N := by
  show (blockAction (-1 : (ZMod N)ˣ) (1 : (ZMod N)ˣ) (negUnit_mul_self N)
      (mul_one (1 : (ZMod N)ˣ)) (Multiplicative.ofAdd 1))
      (Multiplicative.ofAdd (1 : ZMod N), Multiplicative.ofAdd (1 : ZMod N))
    = diagSwap N
  rw [blockAction_ofAdd_one_apply]
  simp [diagSwap]

/-- **③ 严格 ∉ 证明**：`(-1, 1) ∉ ⟨(1, 1)⟩`。
前提 `(1 : ZMod N) + 1 ≠ 0`（即 N ≥ 3 型；N = 5 满足）。
证明：⟨(1,1)⟩ 的元素坐标相等，而 (-1 ≠ 1)。 -/
theorem diagSwap_not_mem {N : ℕ} (h2 : (1 : ZMod N) + 1 ≠ 0) :
    diagSwap N ∉ diagDPow N (1 : ZMod N) := by
  intro hmem
  have hin : diagSwap N ∈ diagSubgroup N := diagDPow_le_diagSubgroup hmem
  have heq : Multiplicative.ofAdd ((-1 : ZMod N) * 1)
      = Multiplicative.ofAdd ((1 : ZMod N) * 1) := hin
  have hcoord : ((-1 : ZMod N) * 1) = ((1 : ZMod N) * 1) :=
    congrArg Multiplicative.toAdd heq
  simp at hcoord
  have e : (1 : ZMod N) + (-1 : ZMod N) = 0 := add_neg_cancel 1
  rw [hcoord] at e
  exact h2 e

/-- **③ 反例主定理**：块对角作用 μ1 = -1、μ2 = 1（N ≥ 3 型）下，
对角子群 `⟨(1,1)⟩` 不满足 `∀ b, φ_b '' D ⊆ D`——
这正是「H∩A 不能当自动正规」的形式化。 -/
theorem diag_not_invariant {N : ℕ} (h2 : (1 : ZMod N) + 1 ≠ 0) :
    ¬ ∀ b : Multiplicative (ZMod 2),
      (negBlockAction N b) '' (↑(diagDPow N (1 : ZMod N)) : Set (BlockGroup N N))
        ⊆ (↑(diagDPow N (1 : ZMod N)) : Set (BlockGroup N N)) := by
  intro h
  have hgen : diagGen N ∈ diagDPow N (1 : ZMod N) := Subgroup.mem_zpowers _
  have himg : (negBlockAction N (Multiplicative.ofAdd 1)) (diagGen N)
      ∈ (↑(diagDPow N (1 : ZMod N)) : Set (BlockGroup N N)) :=
    h (Multiplicative.ofAdd 1) (Set.mem_image_of_mem _ hgen)
  rw [diagSwap_image] at himg
  exact diagSwap_not_mem h2 himg

/-- **③ 具体实例（N1 = N2 = 5，μ1 = -1，μ2 = 1）**。 -/
theorem diagCounterexample_zmod5 :
    ¬ ∀ b : Multiplicative (ZMod 2),
      (negBlockAction 5 b) '' (↑(diagDPow 5 (1 : ZMod 5)) : Set (BlockGroup 5 5))
        ⊆ (↑(diagDPow 5 (1 : ZMod 5)) : Set (BlockGroup 5 5)) :=
  diag_not_invariant (by decide)

/-- **④ 比值型必要条件**：对角子群 `⟨(g,g)⟩` 在块对角作用下不变
⟹ `μ1·g = μ2·g`（标量比 μ1/μ2 必须保持坐标比 g/g = 1）。
反例 ③ 即 μ1·g = -g ≠ g = μ2·g 的情形。 -/
theorem invariant_diag_forces_coordEq {N : ℕ} (μ1 μ2 : (ZMod N)ˣ)
    (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1) (g : ZMod N)
    (hinv : ∀ b : Multiplicative (ZMod 2),
      (blockAction μ1 μ2 h1 h2 b) '' (↑(diagDPow N g) : Set (BlockGroup N N))
        ⊆ (↑(diagDPow N g) : Set (BlockGroup N N))) :
    (μ1 : ZMod N) * g = (μ2 : ZMod N) * g := by
  have hmem : (Multiplicative.ofAdd g, Multiplicative.ofAdd g)
      ∈ diagDPow N g := Subgroup.mem_zpowers _
  have himg : (blockAction μ1 μ2 h1 h2 (Multiplicative.ofAdd 1))
      (Multiplicative.ofAdd g, Multiplicative.ofAdd g)
      ∈ (↑(diagDPow N g) : Set (BlockGroup N N)) :=
    hinv (Multiplicative.ofAdd 1) (Set.mem_image_of_mem _ hmem)
  rw [blockAction_ofAdd_one_apply] at himg
  exact diagDPow_le_diagSubgroup himg

end G2R2
