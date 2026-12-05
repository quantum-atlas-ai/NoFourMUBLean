/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# G0-R0-b · 标量作用判定（循环群的任意自同构都是标量乘）

对应论文前提：arXiv:2608.05321 Theorem B 前提 (ii)——φ 是标量作用：
A 写成不变因子分解后，∃μ_b ∈ (Z_{Exp(A)})^× 使 φ_b(a) = μ_b·a（同一标量乘遍所有循环分量）。

Theorem A 对 φ : Z_{p^k} → Aut(Z_N) 无标量性限制——因为对循环 A = Z_N，
Aut(Z_N) 的元素**就是**标量乘：`ZMod.AddAutEquivUnits : AddAut (ZMod N) ≃* (ZMod N)ˣ`，
且对应关系由 `AddAut.mulLeft : (ZMod N)ˣ →* AddAut (ZMod N)`（环单位的乘法作用）实现。

语义说明（详见 FORMALIZE_LOG.md）：标量作用 μ_b·a 在加法语言下是 zsmul `μ_b • a`；
因此本文件的 `IsScalarAction` 定义为「每个 g 的作用都是某个整数 μ 的 zsmul」，
作用群一律用 `Multiplicative` 记号搬运后的 `MulAut (Multiplicative A)`。
-/
module

public import Mathlib.Data.ZMod.Aut
public import Mathlib.Algebra.Group.End

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false

namespace G0R0

/-- 标量作用（Theorem B 前提 (ii) 的研究稿形式）：每个 `g` 的作用都是
「乘以固定标量 μ」，即加法语言下的 zsmul `μ • a`（μ ∈ (Z_Exp A)^× 的整数代表元）。 -/
def IsScalarAction {G : Type*} [Group G] {A : Type*} [AddGroup A]
    (φ : G →* MulAut (Multiplicative A)) : Prop :=
  ∀ g : G, ∃ μ : ℤ, ∀ a : A, φ g (Multiplicative.ofAdd a) = Multiplicative.ofAdd (μ • a)

/-- 运输引理：`MulAut (Multiplicative α)` 的作用在 `ofAdd a` 上等于其对应的
加法自同构作用在 `a` 上（`MulAutMultiplicative : MulAut (Multiplicative G) ≃* AddAut G`）。 -/
lemma mulAut_ofAdd_apply {α : Type*} [AddGroup α] (f : MulAut (Multiplicative α)) (a : α) :
    f (Multiplicative.ofAdd a) = Multiplicative.ofAdd ((MulAutMultiplicative α) f a) := rfl

/-- **G0-R0-b 核心**：`ZMod N`（加法循环群）的任意自同构都是环单位的乘法（标量乘）。 -/
theorem eq_scalarMul_of_zmod (N : ℕ) (f : AddAut (ZMod N)) (x : ZMod N) :
    f x = (ZMod.AddAutEquivUnits N f).toMul * x := by
  have h1 : f = (ZMod.AddAutEquivUnits N).symm (ZMod.AddAutEquivUnits N f) :=
    (AddEquiv.symm_apply_apply _ _).symm
  conv_lhs => rw [h1]
  rw [ZMod.AddAutEquivUnits_symm_apply]
  rfl

theorem exists_scalarMul_of_zmod (N : ℕ) (f : AddAut (ZMod N)) :
    ∃ μ : (ZMod N)ˣ, ∀ x : ZMod N, f x = μ * x :=
  ⟨(ZMod.AddAutEquivUnits N f).toMul, fun x => eq_scalarMul_of_zmod N f x⟩

/-- 对任意 `MulAut (Multiplicative (ZMod N))`（循环 A 的任意自同构）：
存在整数标量 μ 使作用为 zsmul μ。 -/
lemma isScalar_of_mulAut {N : ℕ} [NeZero N] (f : MulAut (Multiplicative (ZMod N))) :
    ∃ μ : ℤ, ∀ a : ZMod N, f (Multiplicative.ofAdd a) = Multiplicative.ofAdd (μ • a) := by
  let af : AddAut (ZMod N) := Multiplicative.toAdd ((MulAutMultiplicative (ZMod N)) f)
  let u : (ZMod N)ˣ := (ZMod.AddAutEquivUnits N af).toMul
  refine ⟨((u : ZMod N).val : ℤ), fun a => ?_⟩
  rw [mulAut_ofAdd_apply, eq_scalarMul_of_zmod N af,
    zsmul_eq_mul, Int.cast_natCast]
  simp [u, af]

/-- **G0-R0-b 主引理**：循环 A = `ZMod N` 上任意的作用同态都是标量作用。 -/
theorem isScalarAction_of_zmod {G : Type*} [Group G] {N : ℕ} [NeZero N]
    (φ : G →* MulAut (Multiplicative (ZMod N))) : IsScalarAction φ := by
  intro g
  obtain ⟨μ, hμ⟩ := isScalar_of_mulAut (φ g)
  refine ⟨μ, fun a => ?_⟩
  rw [mulAut_ofAdd_apply]
  exact hμ a

end G0R0
