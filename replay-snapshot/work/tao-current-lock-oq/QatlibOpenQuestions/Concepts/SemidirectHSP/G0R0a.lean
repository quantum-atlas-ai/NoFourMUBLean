/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# G0-R0-a · D_N 的半直积建模

对应论文前提：arXiv:2608.05321 Theorem A/B 中出现的半直积语言
`G = A ⋊_φ Z_{p^k}`；本文件把 `D_N = Z_N ⋊_{-1} Z₂` 实例化为 Mathlib 的
`SemidirectProduct`（记号 `N ⋊[φ] G`，其中 `φ : G →* MulAut N`）。

与任务描述的两点 API 出入（均为 Mathlib 实际语义所致，详见 FORMALIZE_LOG.md）：

1. Mathlib 的 `SemidirectProduct` 要求被作用群是**乘法**群且 `φ : G →* MulAut N`。
   `ZMod N` 只有加法群结构，因此 A 取 `Multiplicative (ZMod N)`
   （加法群 `ZMod N` 的乘法记号搬运：元素 `ofAdd a` 对应 `a`，群乘法对应加法）。
   补群 `ZMod 2` 同理取 `Multiplicative (ZMod 2)`——`(ZMod 2, 环乘法)` 不是群。
2. 参数顺序：Mathlib 是 `SemidirectProduct N G φ`（N 正规、G 补群），即
   `D_N = Multiplicative (ZMod N) ⋊[dihedralAction N] Multiplicative (ZMod 2)`。

作用：`b ∈ ZMod 2` 作用在 `ZMod N` 上为乘以 `(-1)^b`：`b = 0` 恒等、
`b = 1` 取负 `a ↦ -a = (-1 : ZMod N) * a`（环单位 `(-1 : ZMod N)` 的
`AddAut.mulLeft` 标量作用）。
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.AddAut
public import Mathlib.Data.ZMod.Basic

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false

namespace G0R0

/-- `ZMod 2` 的元素只能是 `0` 或 `1`。 -/
theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  exact Fin.cases (Or.inl rfl) (fun i => Or.inr (by
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    rfl)) (a : Fin 2)

/-- `Multiplicative` 记号搬运是满射：任意元素都是 `ofAdd` 的像。 -/
theorem eq_ofAdd {α : Type*} (x : Multiplicative α) : ∃ y : α, x = Multiplicative.ofAdd y :=
  ⟨Multiplicative.toAdd x, rfl⟩

/-- 补群 `Multiplicative (ZMod 2)` 的元素只能是单位元 `ofAdd 0` 或 `ofAdd 1`。 -/
theorem mult_zmod_two_cases (a : Multiplicative (ZMod 2)) :
    a = Multiplicative.ofAdd 0 ∨ a = Multiplicative.ofAdd 1 := by
  rcases zmod_two_cases (Multiplicative.toAdd a) with h | h
  · exact Or.inl (by rw [← ofAdd_toAdd a, h])
  · exact Or.inr (by rw [← ofAdd_toAdd a, h])

/-- `(-1 : ZMod N)` 作为环单位：`-1` 的逆是自身，对一切 `N` 成立
（`N = 1` 时 `-1 = 0 = 1` 仍为单位）。 -/
def negUnit (N : ℕ) : (ZMod N)ˣ :=
  Units.mk (-1 : ZMod N) (-1) (by simp) (by simp)

lemma coe_negUnit (N : ℕ) : (negUnit N : ZMod N) = -1 := rfl

/-- 取负自同构 `a ↦ (-1 : ZMod N) * a = -a`，即 D_N 中 `b = 1` 的作用。 -/
def negMulAut (N : ℕ) : MulAut (Multiplicative (ZMod N)) :=
  AddEquiv.toMultiplicative (AddAut.mulLeft (negUnit N))

lemma negMulAut_ofAdd (N : ℕ) (a : ZMod N) :
    negMulAut N (Multiplicative.ofAdd a) = Multiplicative.ofAdd ((-1 : ZMod N) * a) := by
  have h1 : negMulAut N (Multiplicative.ofAdd a)
      = Multiplicative.ofAdd ((negUnit N : ZMod N) * a) := rfl
  rw [h1, coe_negUnit]

/-- `negMulAut` 是对合：`negMulAut N * negMulAut N = 1`。 -/
lemma negMulAut_mul_self (N : ℕ) : negMulAut N * negMulAut N = 1 := by
  ext x
  show negMulAut N (negMulAut N x) = x
  rw [show x = Multiplicative.ofAdd (Multiplicative.toAdd x) from rfl,
    negMulAut_ofAdd, negMulAut_ofAdd]
  simp

/-- D_N 的作用函数（未打包为同态）：`b = 0` 恒等、`b = 1` 取负。 -/
def dihedralFun (N : ℕ) (b : Multiplicative (ZMod 2)) : MulAut (Multiplicative (ZMod N)) :=
  if Multiplicative.toAdd b = 0 then 1 else negMulAut N

lemma dihedralFun_mul (N : ℕ) (a b : Multiplicative (ZMod 2)) :
    dihedralFun N (a * b) = dihedralFun N a * dihedralFun N b := by
  rcases mult_zmod_two_cases a with rfl | rfl <;>
    rcases mult_zmod_two_cases b with rfl | rfl
  · simp [dihedralFun]
  · simp [dihedralFun]
  · simp [dihedralFun]
  · -- a = b = ofAdd 1：ofAdd 1 * ofAdd 1 = ofAdd 0（ZMod 2 中 1 + 1 = 0）
    have hab : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1
        = Multiplicative.ofAdd 0 := by
      show Multiplicative.ofAdd ((1 : ZMod 2) + 1) = _
      rw [show ((1 : ZMod 2) + 1) = 0 from by decide]
    rw [hab]
    simp [dihedralFun, negMulAut_mul_self]

/-- D_N 的作用同态：`b : ZMod 2`（乘法记号）作用为乘以 `(-1)^b`：
`b = 0` 恒等、`b = 1` 取负。 -/
def dihedralAction (N : ℕ) : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod N)) where
  toFun := dihedralFun N
  map_one' := by simp [dihedralFun]
  map_mul' := dihedralFun_mul N

/-- `D_N = Z_N ⋊_{-1} Z₂`：Mathlib `SemidirectProduct` 形式的二面体群。 -/
abbrev DihedralSemidirect (N : ℕ) :=
  Multiplicative (ZMod N) ⋊[dihedralAction N] (Multiplicative (ZMod 2))

lemma dihedralAction_zero (N : ℕ) :
    dihedralAction N (Multiplicative.ofAdd 0) = 1 := by
  show dihedralFun N (Multiplicative.ofAdd 0) = 1
  simp [dihedralFun]

@[simp] lemma dihedralAction_one (N : ℕ) :
    dihedralAction N (Multiplicative.ofAdd 1) = negMulAut N := by
  show dihedralFun N (Multiplicative.ofAdd 1) = negMulAut N
  simp [dihedralFun]

/-- `b = 0` 的作用是恒等。 -/
lemma dihedralAction_zero_apply (N : ℕ) (a : ZMod N) :
    dihedralAction N (Multiplicative.ofAdd 0) (Multiplicative.ofAdd a)
      = Multiplicative.ofAdd a := by
  rw [dihedralAction_zero]
  simp

/-- `b = 1` 的作用是取负（即 `(-1)^b` 中 `b = 1` 的情形：乘以 `(-1 : ZMod N)`）。 -/
lemma dihedralAction_one_apply (N : ℕ) (a : ZMod N) :
    dihedralAction N (Multiplicative.ofAdd 1) (Multiplicative.ofAdd a)
      = Multiplicative.ofAdd ((-1 : ZMod N) * a) := by
  rw [dihedralAction_one, negMulAut_ofAdd]

/-- `D_N` 的阶：`Nat.card (D_N) = 2 * N`。 -/
lemma card_dihedralSemidirect (N : ℕ) :
    Nat.card (DihedralSemidirect N) = 2 * N := by
  rw [SemidirectProduct.card, ← Nat.card_congr (Multiplicative.ofAdd (α := ZMod N)),
    ← Nat.card_congr (Multiplicative.ofAdd (α := ZMod 2)), Nat.card_zmod, Nat.card_zmod]
  ring

end G0R0
