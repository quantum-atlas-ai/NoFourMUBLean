/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# G1-R1 · 二面体 HSP 陪集态：陈述层形式化

对应任务 R1：在 G0R0a 的 `D_N = Multiplicative (ZMod N) ⋊[dihedralAction N] Multiplicative (ZMod 2)`
（`Nat.card = 2N`，见 G0R0a.lean）之上，形式化隐藏子群 `H = ⟨s⟩ ≤ D_N`（`s` 为反射）的
陪集态陈述层：

1. 陪集态密度矩阵系 `{σ_{d,t}}_{(d,t) ∈ Z_N × Z_2}`：`σ_{d,t} = (1/|H|) Σ_{h∈H} |g_{d,t}h⟩⟨g_{d,t}h|`，
   希尔伯特空间 ℂ^{D_N}，基向量按群元 `DihedralSemidirect N` 标记（`ketOf`/`ketBra`）。
2. 平均态：未归一化 `cosetStateSum = Σ_{d,t} σ_{d,t}` 与归一化 `avgState`；
   PGM 成功概率谓词 `PGM_succ N P`：存在 POVM 使均匀系综的平均判别正确概率 ≥ P。
3. 可证结构引理（均无 sorry）：
   - `cosetState_isHermitian / cosetState_posSemidef / cosetState_trace`（密度矩阵性）；
   - `cosetState_support`（支撑含于 d-块 `{left = ofAdd d}`）；
   - `cosetState_mul_zero`（不同 coset 指标 d ≠ d' 的态乘积为零，即支撑正交）；
   - `cosetState_blockMix` / `cosetState_congr_t`（t-块分解与 t-冗余）；
   - `block_perfect`（固定 u-块内块态 `{ρ^{(u)}_d}_d` 两两正交 ⇒ 存在 POVM 完美判别，
     均匀成功概率 = 1）：PGM 在 t-块内判别的 reduction 引理。
4. 样本复杂度谓词（statement-level 定义）：
   `ketProd` / `cosetStateTensor`（k 副本乘积态 σ^{⊗k} 的直积编码）、
   `SampleComplexity N k`（k 副本成功概率 ≥ 2/3）、`SampleComplexityAtMost N K`
   （≤ K 个副本即可达 2/3）。

不证（留待 R2）：PGM（平方根测量）的最优性、具体样本复杂度数值。
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import QatlibOpenQuestions.Concepts.SemidirectHSP.G0R0a

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false

open ComplexOrder ComplexConjugate Complex Matrix Finset

noncomputable section

namespace G1R1

/-! ## 0. 通用秩一算子（任意有限指标集） -/

/-- 坐标基向量 `|g⟩`：由指标点标记的标准基。 -/
def ketOf {n : Type} [DecidableEq n] (g : n) : n → ℂ :=
  fun i => if i = g then 1 else 0

lemma ketOf_self {n : Type} [DecidableEq n] (g : n) : ketOf g g = 1 := by
  rw [ketOf]
  exact if_pos rfl

lemma ketOf_ne {n : Type} [DecidableEq n] {g i : n} (h : i ≠ g) : ketOf g i = 0 := if_neg h

/-- 秩一算子 `|v⟩⟨v|`。 -/
def ketBra {n : Type} (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => v i * conj (v j)

lemma ketBra_apply {n : Type} (v : n → ℂ) (i j : n) :
    ketBra v i j = v i * conj (v j) := rfl

/-- `conj` 与 `star` 在 ℂ 上是同一运算（仅语法形式不同）。 -/
lemma star_eq_conj (z : ℂ) : star z = conj z := rfl

/-- `conj` 是环同态：与乘法交换。 -/
lemma conj_mulD (z w : ℂ) : conj (z * w) = conj z * conj w :=
  map_mul (starRingEnd ℂ) z w

lemma ketBra_conjTranspose_eq {n : Type} (v : n → ℂ) : (ketBra v)ᴴ = ketBra v := by
  funext i j
  simp only [Matrix.conjTranspose_apply, ketBra_apply]
  rw [star_eq_conj, conj_mulD, Complex.conj_conj]
  exact mul_comm _ _

lemma ketBra_isHermitian {n : Type} (v : n → ℂ) : (ketBra v).IsHermitian :=
  ketBra_conjTranspose_eq v

lemma ketBra_apply_zero {n : Type} [DecidableEq n] {g i j : n}
    (h : i ≠ g ∨ j ≠ g) : ketBra (ketOf g) i j = 0 := by
  rw [ketBra_apply]
  rcases h with h | h
  · rw [ketOf_ne h, zero_mul]
  · rw [ketOf_ne h, map_zero (starRingEnd ℂ), mul_zero]

lemma ketOf_dotProduct {n : Type} [Fintype n] [DecidableEq n] (g : n) (x : n → ℂ) :
    star x ⬝ᵥ ketOf g = conj (x g) := by
  show (∑ i, star x i * ketOf g i) = _
  rw [Finset.sum_eq_single g (fun i _ hi => by simp [ketOf_ne hi])
    (fun hn => absurd (Finset.mem_univ g) hn), ketOf_self, mul_one]
  exact star_eq_conj (x g)

lemma ketOf_star_dotProduct {n : Type} [Fintype n] [DecidableEq n] (g : n) (x : n → ℂ) :
    star (ketOf g) ⬝ᵥ x = x g := by
  show (∑ i, star (ketOf g i) * x i) = _
  rw [Finset.sum_eq_single g (fun i _ hi => by simp [ketOf_ne hi])
    (fun hn => absurd (Finset.mem_univ g) hn), ketOf_self, star_one, one_mul]

/-- `dotProduct` 的 star 对称：`star v ⬝ᵥ x = conj (star x ⬝ᵥ v)`。 -/
lemma dotProduct_star {n : Type} [Fintype n] (v x : n → ℂ) :
    star v ⬝ᵥ x = conj (star x ⬝ᵥ v) := by
  have h := Matrix.star_dotProduct_star v (star x)
  rw [star_star x] at h
  rw [h]
  exact star_eq_conj _

/-- 秩一算子的二次型：`x† |v⟩⟨v| x = ⟨x|v⟩ · conj(⟨x|v⟩)`。 -/
lemma dotProduct_ketBra_mulVec {n : Type} [Fintype n] (v x : n → ℂ) :
    star x ⬝ᵥ (ketBra v *ᵥ x) = (star x ⬝ᵥ v) * (star v ⬝ᵥ x) := by
  have h1 : ∀ i, (ketBra v *ᵥ x) i = v i * (star v ⬝ᵥ x) := by
    intro i
    simp only [Matrix.mulVec, ketBra, Matrix.of_apply, dotProduct]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  calc star x ⬝ᵥ (ketBra v *ᵥ x)
      = ∑ i, star x i * (ketBra v *ᵥ x) i := rfl
    _ = ∑ i, star x i * (v i * (star v ⬝ᵥ x)) := Finset.sum_congr rfl (fun i _ => by rw [h1 i])
    _ = (∑ i, star x i * v i) * (star v ⬝ᵥ x) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    _ = (star x ⬝ᵥ v) * (star v ⬝ᵥ x) := rfl

/-- 每个秩一算子 `|v⟩⟨v|` 都是半正定的。 -/
lemma ketBra_posSemidef {n : Type} [Fintype n] (v : n → ℂ) : (ketBra v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (ketBra_isHermitian v) ?_
  intro x
  rw [dotProduct_ketBra_mulVec, dotProduct_star, ← Complex.normSq_eq_conj_mul_self]
  exact RCLike.ofReal_nonneg.mpr (Complex.normSq_nonneg _)

/-- PSD 对非负实数倍封闭。 -/
lemma PosSemidef_smulR {m : Type} [Fintype m] (M : Matrix m m ℂ) (hM : M.PosSemidef)
    (r : ℝ) (hr : 0 ≤ r) : (((r : ℂ)) • M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · show ((((r : ℂ)) • M)ᴴ) = ((r : ℂ)) • M
    rw [Matrix.conjTranspose_smul, star_eq_conj, conj_ofReal,
      show Mᴴ = M from hM.isHermitian]
  · intro x
    obtain ⟨hzre, hzim⟩ := RCLike.le_iff_re_im.mp (hM.dotProduct_mulVec_nonneg x)
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RCLike.le_iff_re_im]
    refine ⟨?_, ?_⟩
    · show (0 : ℝ) ≤ Complex.re ((r : ℂ) * (star x ⬝ᵥ (M *ᵥ x)))
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hr hzre
    · show (0 : ℝ) = Complex.im ((r : ℂ) * (star x ⬝ᵥ (M *ᵥ x)))
      rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
      rw [show Complex.im (star x ⬝ᵥ (M *ᵥ x)) = 0 from
        hzim.symm.trans (show RCLike.im (0 : ℂ) = 0 from map_zero _)]
      norm_num

section Dihedral

variable (N : ℕ) [_nonzero : NeZero N]

/-- `DihedralSemidirect N` 有限（`|D_N| = 2N`）。 -/
instance instFintypeD : Fintype (G0R0.DihedralSemidirect N) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- 阶：`|D_N| = 2N`。 -/
lemma card_D : Fintype.card (G0R0.DihedralSemidirect N) = 2 * N := by
  rw [← Nat.card_eq_fintype_card]
  exact G0R0.card_dihedralSemidirect N

/-! ## 1. 隐藏子群 `H = ⟨s⟩` 与陪集态 `σ_{d,t}` -/

/-- 反射 `s = ⟨1, ofAdd 1⟩ ∈ D_N`（二面体群的反射生成元）。 -/
def reflElt : G0R0.DihedralSemidirect N := ⟨1, Multiplicative.ofAdd 1⟩

lemma dihedralAction_one_one :
    G0R0.dihedralAction N (Multiplicative.ofAdd (1 : ZMod 2))
      (1 : Multiplicative (ZMod N)) = 1 := by
  have h : ((1 : Multiplicative (ZMod N)) : Multiplicative (ZMod N)) = Multiplicative.ofAdd 0 := rfl
  rw [h, G0R0.dihedralAction_one_apply, mul_zero, ofAdd_zero]

lemma reflElt_sq : reflElt N * reflElt N = 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · rw [SemidirectProduct.mul_left]
    show (1 : Multiplicative (ZMod N)) *
      G0R0.dihedralAction N (Multiplicative.ofAdd 1) (1 : Multiplicative (ZMod N)) = 1
    rw [dihedralAction_one_one, one_mul]
  · rw [SemidirectProduct.mul_right]
    show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = (1 : Multiplicative (ZMod 2))
    have h : (((1 : ZMod 2)) + 1) = 0 := by decide
    rw [← ofAdd_add, h, ofAdd_zero]

lemma reflElt_inv : (reflElt N)⁻¹ = reflElt N := inv_eq_iff_mul_eq_one.mpr (reflElt_sq N)

/-- `H = ⟨s⟩` 的元素只有 `e` 与 `s`（`s` 对合）。 -/
lemma mem_reflElt_zpowers {g} (hg : g ∈ Subgroup.zpowers (reflElt N)) :
    g = 1 ∨ g = reflElt N := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hg
  subst hm
  clear hg
  induction m using Int.induction_on with
  | zero => exact Or.inl (zpow_zero _)
  | succ n ih =>
    rw [_root_.zpow_add, zpow_one]
    rcases ih with h | h
    · rw [h, one_mul]; exact Or.inr rfl
    · rw [h, reflElt_sq]; exact Or.inl rfl
  | pred n ih =>
    have hshift : (((-↑n : ℤ)) - 1) = -↑n + (-1 : ℤ) := by ring
    rw [hshift, _root_.zpow_add, _root_.zpow_neg_one, reflElt_inv]
    rcases ih with h | h
    · rw [h, one_mul]; exact Or.inr rfl
    · rw [h, reflElt_sq]; exact Or.inl rfl

/-- 陪集代表 `g_{d,t} = ⟨ofAdd d, ofAdd t⟩`。 -/
def cosetRep (d : ZMod N) (t : ZMod 2) : G0R0.DihedralSemidirect N :=
  ⟨Multiplicative.ofAdd d, Multiplicative.ofAdd t⟩

lemma cosetRep_mul_reflElt (d : ZMod N) (t : ZMod 2) :
    cosetRep N d t * reflElt N = cosetRep N d (t + 1) := by
  refine SemidirectProduct.ext ?_ ?_
  · rw [SemidirectProduct.mul_left]
    show Multiplicative.ofAdd d *
      G0R0.dihedralAction N (Multiplicative.ofAdd t) (1 : Multiplicative (ZMod N))
      = Multiplicative.ofAdd d
    rw [map_one, mul_one]
  · rw [SemidirectProduct.mul_right]
    show Multiplicative.ofAdd t * Multiplicative.ofAdd 1 = Multiplicative.ofAdd (t + 1)
    exact ofAdd_add _ _

lemma cosetRep_left_injective (t t' : ZMod 2) {d d' : ZMod N}
    (hc : cosetRep N d t = cosetRep N d' t') : d = d' := by
  exact Multiplicative.ofAdd.injective
    (show Multiplicative.ofAdd d = Multiplicative.ofAdd d' from
      congrArg SemidirectProduct.left hc)

lemma cosetRep_ne_left {d d' : ZMod N} (t t') (h : d ≠ d') :
    cosetRep N d t ≠ cosetRep N d' t' := fun hc =>
  h (cosetRep_left_injective N t t' hc)

lemma cosetRep_ne_right {d : ZMod N} {u u' : ZMod 2} (h : u ≠ u') :
    cosetRep N d u ≠ cosetRep N d u' := by
  intro hc
  apply h
  exact Multiplicative.ofAdd.injective
    (show Multiplicative.ofAdd u = Multiplicative.ofAdd u' from
      congrArg SemidirectProduct.right hc)

lemma mul_reflElt_injective : Function.Injective
    (fun g : G0R0.DihedralSemidirect N => g * reflElt N) := by
  intro g g' hc
  have h1 : g * reflElt N = g' * reflElt N := hc
  calc g = g * reflElt N * (reflElt N)⁻¹ := by
        rw [mul_assoc, reflElt_inv, reflElt_sq, mul_one]
    _ = g' * reflElt N * (reflElt N)⁻¹ := by rw [h1]
    _ = g' := by rw [mul_assoc, reflElt_inv, reflElt_sq, mul_one]

/-- ① 陪集态 `σ_{d,t} = (1/|H|) Σ_{h∈H} |g_{d,t} h⟩⟨g_{d,t} h|`；
`H = ⟨s⟩ = {e, s}`，`|H| = 2`，即 `(1/2)(|g⟩⟨g| + |g s⟩⟨g s|)`。 -/
def cosetState (d : ZMod N) (t : ZMod 2) :
    Matrix (G0R0.DihedralSemidirect N) (G0R0.DihedralSemidirect N) ℂ :=
  (((2 : ℝ)⁻¹ : ℝ) : ℂ) •
    (ketBra (ketOf (cosetRep N d t)) +
      ketBra (ketOf (cosetRep N d t * reflElt N)))

lemma cosetState_eq (d t) :
    cosetState N d t =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) •
        (ketBra (ketOf (cosetRep N d t)) +
          ketBra (ketOf (cosetRep N d t * reflElt N))) := rfl

lemma cosetState_eq' (d t) :
    cosetState N d t =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) •
        (ketBra (ketOf (cosetRep N d t)) +
          ketBra (ketOf (cosetRep N d (t + 1)))) := by
  rw [cosetState_eq, cosetRep_mul_reflElt]

/-- **密度矩阵性**：`σ_{d,t}` Hermitian。 -/
lemma cosetState_conjTranspose_eq (d t) :
    (cosetState N d t)ᴴ = cosetState N d t := by
  rw [cosetState_eq, Matrix.conjTranspose_smul, star_eq_conj, conj_ofReal,
    Matrix.conjTranspose_add, ketBra_conjTranspose_eq, ketBra_conjTranspose_eq]

lemma cosetState_isHermitian (d t) : (cosetState N d t).IsHermitian :=
  cosetState_conjTranspose_eq N d t

/-- **密度矩阵性**：`σ_{d,t}` 半正定。 -/
lemma cosetState_posSemidef (d t) : (cosetState N d t).PosSemidef := by
  rw [cosetState_eq]
  exact PosSemidef_smulR _ ((ketBra_posSemidef _).add (ketBra_posSemidef _)) ((2 : ℝ)⁻¹ : ℝ)
    (by positivity)

lemma ketBra_ketOf_trace {n : Type} [Fintype n] [DecidableEq n] (g : n) :
    (ketBra (ketOf g)).trace = 1 := by
  show (∑ i, ketBra (ketOf g) i i) = 1
  rw [Finset.sum_eq_single g (fun i _ hi => by simp [ketBra_apply, ketOf_ne hi])
    (fun hn => absurd (Finset.mem_univ g) hn), ketBra_apply, ketOf_self]
  simp

lemma ketBra_ketOf_mul_self {n : Type} [Fintype n] [DecidableEq n] (g : n) :
    ketBra (ketOf g) * ketBra (ketOf g) = ketBra (ketOf g) := by
  funext i j
  simp only [Matrix.mul_apply, ketBra_apply, ketOf]
  by_cases hi : i = g
  · rw [if_pos hi]
    rw [Finset.sum_eq_single g
      (fun k _ hk => by simp [hk]) (fun hn => absurd (Finset.mem_univ g) hn)]
    simp [hi]
  · rw [if_neg hi]
    simp

/-- **密度矩阵性**：`Tr σ_{d,t} = 1`。 -/
lemma cosetState_trace (d t) : (cosetState N d t).trace = 1 := by
  rw [cosetState_eq, Matrix.trace_smul, Matrix.trace_add, ketBra_ketOf_trace,
    ketBra_ketOf_trace]
  norm_num

/-- ③ 支撑结构：`σ_{d,t}` 的非零元只出现在 `left` 分量为 `ofAdd d` 的行/列，
即 `supp σ_{d,t} ⊆ B_d := span{|⟨a,b⟩⟩ : a = d}`。 -/
lemma cosetState_support (d t) {i j} (h : cosetState N d t i j ≠ 0) :
    i.left = Multiplicative.ofAdd d ∧ j.left = Multiplicative.ofAdd d := by
  rw [cosetState_eq', Matrix.smul_apply, Matrix.add_apply] at h
  have hsum : ketBra (ketOf (cosetRep N d t)) i j +
      ketBra (ketOf (cosetRep N d (t + 1))) i j ≠ 0 := by
    intro hz
    rw [hz, smul_zero] at h
    exact h rfl
  by_contra hcon
  rcases not_and_or.mp hcon with hicon | hjcon
  · have hi1 : i ≠ cosetRep N d t := fun hc => hicon (by rw [hc]; rfl)
    have hi2 : i ≠ cosetRep N d (t + 1) := fun hc => hicon (by rw [hc]; rfl)
    rw [ketBra_apply_zero (Or.inl hi1), ketBra_apply_zero (Or.inl hi2), add_zero] at hsum
    exact hsum rfl
  · have hj1 : j ≠ cosetRep N d t := fun hc => hjcon (by rw [hc]; rfl)
    have hj2 : j ≠ cosetRep N d (t + 1) := fun hc => hjcon (by rw [hc]; rfl)
    rw [ketBra_apply_zero (Or.inr hj1), ketBra_apply_zero (Or.inr hj2), add_zero] at hsum
    exact hsum rfl

/-- ③ 正交结构：不同 coset 的基投影乘积为零。 -/
lemma ketBra_ketOf_mul_zero {g h : G0R0.DihedralSemidirect N} (hne : g ≠ h) :
    ketBra (ketOf g) * ketBra (ketOf h) = 0 := by
  funext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  by_cases hi : i = g
  · refine Finset.sum_eq_zero (fun k _ => ?_)
    simp only [ketBra_apply, ketOf]
    rw [if_pos hi]
    by_cases hk : k = g
    · rw [if_pos hk, if_neg (fun hc : k = h => hne (hk.symm.trans hc))]
      simp
    · rw [if_neg hk, map_zero (starRingEnd ℂ), mul_zero, zero_mul]
  · refine Finset.sum_eq_zero (fun k _ => ?_)
    simp only [ketBra_apply, ketOf]
    rw [if_neg hi]
    simp

/-- ③ 正交结构：`d ≠ d'` 时 `σ_{d,t} σ_{d',t'} = 0`（不同 coset 的态支撑正交）。 -/
lemma cosetState_mul_zero {d d' : ZMod N} (h : d ≠ d') (t t') :
    cosetState N d t * cosetState N d' t' = 0 := by
  have h1 : ∀ (X Y : Matrix (G0R0.DihedralSemidirect N) (G0R0.DihedralSemidirect N) ℂ),
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) • X * (((2 : ℝ)⁻¹ : ℝ) : ℂ) • Y
        = ((((2 : ℝ)⁻¹ : ℝ) : ℂ) * (((2 : ℝ)⁻¹ : ℝ) : ℂ)) • (X * Y) := by
    intro X Y
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hne1 : cosetRep N d t ≠ cosetRep N d' t' := cosetRep_ne_left N t t' h
  have hne2 : cosetRep N d (t + 1) ≠ cosetRep N d' t' := cosetRep_ne_left N (t + 1) t' h
  have hne3 : cosetRep N d t ≠ cosetRep N d' (t' + 1) := cosetRep_ne_left N t (t' + 1) h
  have hne4 : cosetRep N d (t + 1) ≠ cosetRep N d' (t' + 1) :=
    cosetRep_ne_left N (t + 1) (t' + 1) h
  rw [cosetState_eq, cosetState_eq, h1]
  simp only [Matrix.mul_add, Matrix.add_mul]
  have z1 : ketBra (ketOf (cosetRep N d t)) * ketBra (ketOf (cosetRep N d' t')) = 0 :=
    ketBra_ketOf_mul_zero N hne1
  have z2 : ketBra (ketOf (cosetRep N d t * reflElt N)) * ketBra (ketOf (cosetRep N d' t')) = 0 :=
    ketBra_ketOf_mul_zero N
      (fun hc => hne2 ((cosetRep_mul_reflElt N d t).symm.trans hc))
  have z3 : ketBra (ketOf (cosetRep N d t)) *
      ketBra (ketOf (cosetRep N d' t' * reflElt N)) = 0 :=
    ketBra_ketOf_mul_zero N
      (fun hc => hne3 (hc.trans (cosetRep_mul_reflElt N d' t')))
  have z4 : ketBra (ketOf (cosetRep N d t * reflElt N)) *
      ketBra (ketOf (cosetRep N d' t' * reflElt N)) = 0 :=
    ketBra_ketOf_mul_zero N (fun hc => hne4
      ((cosetRep_mul_reflElt N d t).symm.trans (hc.trans (cosetRep_mul_reflElt N d' t'))))
  rw [z1, z2, z3, z4]
  simp

/-- `ZMod 2` 上的求和只有两项。 -/
lemma sum_zmod2 {β : Type} [AddCommMonoid β] (f : ZMod 2 → β) :
    ∑ u : ZMod 2, f u = f 0 + f 1 := by
  have h1 : (Finset.univ : Finset (ZMod 2)) = insert 0 {1} := by
    ext u
    rcases G0R0.zmod_two_cases u with rfl | rfl
    · simp
    · simp
  rw [h1, Finset.sum_insert (by decide), Finset.sum_singleton]

/-- ② t-块分解：`σ_{d,t} = (1/2) Σ_{u ∈ Z_2} |⟨d, t+u⟩⟩⟨⟨d, t+u⟩|`
（块内纯态的均匀混合）。 -/
lemma cosetState_blockMix (d t) :
    cosetState N d t =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ∑ u : ZMod 2, ketBra (ketOf (cosetRep N d (t + u))) := by
  rw [sum_zmod2, add_zero, cosetState_eq']

/-- ③ t-冗余：`σ_{d,t}` 与 `t` 无关（同一 coset 的两个代表给出同一陪集态）。 -/
lemma cosetState_congr_t (d) (t t' : ZMod 2) : cosetState N d t = cosetState N d t' := by
  rw [cosetState_blockMix, cosetState_blockMix]
  have e1 : (∑ u : ZMod 2, ketBra (ketOf (cosetRep N d (t + u))))
      = ∑ u : ZMod 2, ketBra (ketOf (cosetRep N d u)) :=
    Fintype.sum_equiv (Equiv.addLeft t) _ _ (fun _ => rfl)
  have e2 : (∑ u : ZMod 2, ketBra (ketOf (cosetRep N d (t' + u))))
      = ∑ u : ZMod 2, ketBra (ketOf (cosetRep N d u)) :=
    Fintype.sum_equiv (Equiv.addLeft t') _ _ (fun _ => rfl)
  rw [e1, ← e2]

/-! ## 2. 平均态与 PGM 成功概率谓词 -/

/-- ② 未归一化平均态 `Σ_{d,t} σ_{d,t}`。 -/
def cosetStateSum : Matrix (G0R0.DihedralSemidirect N) (G0R0.DihedralSemidirect N) ℂ :=
  ∑ p : ZMod N × ZMod 2, cosetState N p.1 p.2

lemma cosetStateSum_eq :
    cosetStateSum N = ∑ p : ZMod N × ZMod 2, cosetState N p.1 p.2 := rfl

/-- ② 归一化平均态 `Σ = (1/2N) Σ_{d,t} σ_{d,t}`。 -/
def avgState : Matrix (G0R0.DihedralSemidirect N) (G0R0.DihedralSemidirect N) ℂ :=
  ((((2 * N : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • cosetStateSum N

lemma avgState_eq :
    avgState N = ((((2 * N : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • cosetStateSum N := rfl

lemma avgState_conjTranspose_eq : (avgState N)ᴴ = avgState N := by
  rw [avgState_eq, Matrix.conjTranspose_smul, star_eq_conj, conj_ofReal]
  simp only [cosetStateSum]
  rw [Matrix.conjTranspose_sum,
    Finset.sum_congr rfl
      (fun (p : ZMod N × ZMod 2) (_ : p ∈ Finset.univ) => cosetState_conjTranspose_eq N p.1 p.2)]

lemma avgState_isHermitian : (avgState N).IsHermitian := avgState_conjTranspose_eq N

lemma avgState_posSemidef : (avgState N).PosSemidef := by
  rw [avgState_eq]
  exact PosSemidef_smulR _
    (Matrix.posSemidef_sum Finset.univ
      (fun (p : ZMod N × ZMod 2) (_ : p ∈ Finset.univ) => cosetState_posSemidef N p.1 p.2))
    (((2 * N : ℕ) : ℝ)⁻¹ : ℝ) (by positivity)

/-- 平均态的迹：`Tr Σ = 1`。 -/
lemma avgState_trace : (avgState N).trace = 1 := by
  have hN : N ≠ 0 := NeZero.ne N
  have h2N : (Complex.ofReal ((2 * N : ℕ) : ℝ)) ≠ 0 := by
    intro hc
    simp only [ne_eq, Complex.ofReal_eq_zero, Nat.cast_eq_zero] at hc
    exact NeZero.ne N (by omega)
  have htr : (cosetStateSum N).trace = ((2 * N : ℕ) : ℝ) := by
    rw [cosetStateSum_eq, Matrix.trace_sum,
      Finset.sum_congr rfl (fun p _ => cosetState_trace N p.1 p.2), Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ZMod.card N, ZMod.card 2]
    push_cast
    ring
  rw [avgState_eq, Matrix.trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul,
    Complex.ofReal_eq_one]
  refine inv_mul_cancel₀ ?_
  push_cast
  exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne N))

/-! ## 3. POVM 与成功概率 -/

/-- POVM：效应族（每个效应半正定，总和为恒等）。 -/
structure POVM (ι n : Type) [Fintype ι] [Fintype n] [DecidableEq n] where
  E : ι → Matrix n n ℂ
  pos : ∀ i, (E i).PosSemidef
  complete : ∑ i, E i = 1

/-- 均匀先验下的平均判别成功概率：`(1/|ι|) Σ_i Tr(E_i σ_i)`（取实部）。 -/
def succProb (ι n : Type) [Fintype ι] [Fintype n] [DecidableEq n] (M : POVM ι n)
    (σ : ι → Matrix n n ℂ) : ℝ :=
  ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i, ((M.E i * σ i).trace).re

/-- 带「拒绝」结局的 POVM 的成功概率：效应按 `Option ι` 编号，
只统计 `some i` 结局（拒绝结局不计成功）。 -/
def succProbOpt (ι n : Type) [Fintype ι] [Fintype n] [DecidableEq n]
    (M : POVM (Option ι) n) (σ : ι → Matrix n n ℂ) : ℝ :=
  ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i, ((M.E (some i) * σ i).trace).re

/-- ③ PGM 成功概率谓词：`PGM_succ N P` ⇔ 存在 POVM 使陪集态系综
`{σ_{d,t}}_{(d,t) ∈ Z_N × Z_2}` 的均匀平均判别正确概率 ≥ P。 -/
def PGM_succ (P : ℝ) : Prop :=
  ∃ M : POVM (ZMod N × ZMod 2) (G0R0.DihedralSemidirect N),
    succProb (ZMod N × ZMod 2) (G0R0.DihedralSemidirect N) M
      (fun p => cosetState N p.1 p.2) ≥ P

/-! ## 4. t-块内的完美判别（reduction 引理） -/

/-- 固定 `u`，块内纯态投影之和 = `u`-块的坐标投影（对角矩阵）。 -/
lemma sum_blockProjectors (u : ZMod 2) :
    (∑ d : ZMod N, ketBra (ketOf (cosetRep N d u)))
      = Matrix.diagonal (fun i =>
          if i ∈ Finset.univ.image (fun d => cosetRep N d u) then (1 : ℂ) else 0) := by
  funext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply, if_pos rfl]
    by_cases hi : i ∈ Finset.univ.image (fun d => cosetRep N d u)
    · obtain ⟨d₀, -, rfl⟩ := Finset.mem_image.mp hi
      have hterm : ∀ d : ZMod N, d ≠ d₀ →
          ketBra (ketOf (cosetRep N d u)) (cosetRep N d₀ u) (cosetRep N d₀ u) = 0 := by
        intro d hd
        rw [ketBra_apply, ketOf_ne (fun hc => hd ((cosetRep_left_injective N u u hc).symm)),
          zero_mul]
      rw [Finset.sum_eq_single d₀ (fun d _ hd => hterm d hd)
        (fun hn => absurd (Finset.mem_univ d₀) hn), ketBra_apply, ketOf_self]
      simp [hi]
    · have h0 : ∀ d : ZMod N, ketBra (ketOf (cosetRep N d u)) i i = 0 := by
        intro d
        have hmem : ∀ (hc : i = cosetRep N d u), False := by
          intro hc
          subst hc
          exact hi (Finset.mem_image_of_mem (fun d => cosetRep N d u) (Finset.mem_univ d))
        rw [ketBra_apply, ketOf_ne hmem, zero_mul]
      rw [Finset.sum_eq_zero (fun d (_ : d ∈ Finset.univ) => h0 d), if_neg hi]
  · rw [Matrix.diagonal_apply, if_neg hij, Finset.sum_eq_zero]
    · intro d _
      simp only [ketBra_apply, ketOf]
      by_cases he : i = cosetRep N d u
      · have hjg : j ≠ cosetRep N d u := fun hc => hij (by rw [he]; exact hc.symm)
        rw [if_pos he, if_neg hjg, map_zero (starRingEnd ℂ), mul_zero]
      · rw [if_neg he, zero_mul]

/-- 固定 `u`：块态 `{ρ^{(u)}_d}_d` 与其和的补构成 POVM 的效应函数
（`some d` 判 `d`，`none` 拒绝）。 -/
def blockPOVM_E (u : ZMod 2) : Option (ZMod N) →
    Matrix (G0R0.DihedralSemidirect N) (G0R0.DihedralSemidirect N) ℂ :=
  fun i =>
    match i with
    | some d => ketBra (ketOf (cosetRep N d u))
    | none => 1 - ∑ d : ZMod N, ketBra (ketOf (cosetRep N d u))

lemma blockPOVM_E_some (u : ZMod 2) (d : ZMod N) :
    blockPOVM_E N u (some d) = ketBra (ketOf (cosetRep N d u)) := by
  simp [blockPOVM_E]

lemma blockPOVM_E_none (u : ZMod 2) :
    blockPOVM_E N u none = 1 - ∑ d : ZMod N, ketBra (ketOf (cosetRep N d u)) := by
  simp [blockPOVM_E]

/-- 固定 `u`（补效应的半正定性）：`I - Σ_d ρ^{(u)}_d` 半正定（其和为 u-块坐标投影）。 -/
lemma blockPOVM_residue_posSemidef (u : ZMod 2) :
    (1 - ∑ d : ZMod N, ketBra (ketOf (cosetRep N d u))).PosSemidef := by
  rw [sum_blockProjectors]
  have hsub : (1 - Matrix.diagonal
      (fun i : G0R0.DihedralSemidirect N =>
        if i ∈ Finset.univ.image (fun d => cosetRep N d u) then (1 : ℂ) else 0))
      = Matrix.diagonal (fun i : G0R0.DihedralSemidirect N =>
        1 - (if i ∈ Finset.univ.image (fun d => cosetRep N d u) then (1 : ℂ) else 0)) := by
    funext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ Finset.univ.image (fun d => cosetRep N d u)
      · simp [Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply, hi]
      · simp [Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply, hi]
    · simp [Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply, hij]
  rw [hsub]
  exact Matrix.PosSemidef.diagonal (fun i => by
    by_cases hi : i ∈ Finset.univ.image (fun d => cosetRep N d u)
    · simp [hi]
    · simp [hi])

/-- 固定 `u`：blockPOVM 的完备性 `∑_i E_i = I`。 -/
lemma blockPOVM_complete (u : ZMod 2) : (∑ i, blockPOVM_E N u i) = 1 := by
  rw [Fintype.sum_option, blockPOVM_E_none,
    Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) => blockPOVM_E_some N u d)]
  abel

/-- 固定 `u`：块态 `{ρ^{(u)}_d}_d` 与其和的补构成 POVM（`some d` 判 `d`，`none` 拒绝）。 -/
def blockPOVM (u : ZMod 2) :
    POVM (Option (ZMod N)) (G0R0.DihedralSemidirect N) where
  E := blockPOVM_E N u
  pos := by
    intro i
    cases i with
    | none => rw [blockPOVM_E_none]; exact blockPOVM_residue_posSemidef N u
    | some d => rw [blockPOVM_E_some]; exact ketBra_posSemidef _
  complete := blockPOVM_complete N u

/-- ③ **reduction 引理**：固定 `u ∈ Z_2`，块内态 `{ρ^{(u)}_d = |⟨d,u⟩⟩⟨⟨d,u⟩|}_d`
两两正交（不同 `d` 支撑不相交），故存在 POVM（把块投影本身作为效应，补投影作拒绝结局）
在 u-块内完美判别：均匀平均成功概率 = 1。于是原 PGM 任务约化为
「t-块分解 + 块内判别」。 -/
theorem block_perfect (u : ZMod 2) :
    succProbOpt (ZMod N) (G0R0.DihedralSemidirect N) (blockPOVM N u)
      (fun d => ketBra (ketOf (cosetRep N d u))) = 1 := by
  have hN : ((N : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [succProbOpt, ZMod.card N]
  have hterm : ∀ d : ZMod N,
      (((blockPOVM N u).E (some d) * ketBra (ketOf (cosetRep N d u))).trace.re) = 1 := by
    intro d
    simp only [blockPOVM]
    rw [blockPOVM_E_some, ketBra_ketOf_mul_self, ketBra_ketOf_trace]
    simp
  rw [Finset.sum_congr rfl (fun d _ => hterm d), Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, ZMod.card N, mul_one]
  rw [inv_mul_cancel₀ hN]

/-! ## 5. k 副本乘积态与样本复杂度谓词 -/

/-- k 副本乘积态的分支向量 `x^u = ⊗_j |⟨d, u j⟩⟩`（张量积坐标 = `Fin k → D_N`）。 -/
def ketProd (k : ℕ) (d : ZMod N) (u : Fin k → ZMod 2) :
    (Fin k → G0R0.DihedralSemidirect N) → ℂ :=
  fun w => ∏ j, ketOf (cosetRep N d (u j)) (w j)

lemma ketProd_apply (k d u w) :
    ketProd N k d u w = ∏ j : Fin k, ketOf (cosetRep N d (u j)) (w j) := rfl

lemma prod_conj_prod {k : ℕ} (f : Fin k → ℂ) :
    (∏ j, f j) * conj (∏ j, f j) = ∏ j, (f j * conj (f j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ((∏ i : Fin k, f i.castSucc) * f (Fin.last k)) *
        (conj (∏ i : Fin k, f i.castSucc) * conj (f (Fin.last k)))
        = ((∏ i : Fin k, f i.castSucc) * conj (∏ i : Fin k, f i.castSucc)) *
          (f (Fin.last k) * conj (f (Fin.last k))) := by ring
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, conj_mulD, h1,
      ih (fun i => f (Fin.castSucc i))]

lemma sum_prod_indicator {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (x : Fin k → κ) :
    ∑ w : Fin k → κ, ∏ j, (if w j = x j then (1 : ℂ) else 0) = 1 := by
  have h := Finset.sum_eq_single (M := ℂ) (s := Finset.univ)
    (f := fun w : Fin k → κ => ∏ j : Fin k, (if w j = x j then (1 : ℂ) else 0)) x
    (fun w _ hw => by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
      exact Finset.prod_eq_zero (i := j) (Finset.mem_univ _) (if_neg hj))
    (fun hn => absurd hn (by simp))
  simpa using h

lemma ketBra_ketProd_trace (k : ℕ) (d : ZMod N) (u : Fin k → ZMod 2) :
    (ketBra (ketProd N k d u)).trace = 1 := by
  show (∑ w : Fin k → G0R0.DihedralSemidirect N,
    ketBra (ketProd N k d u) w w) = (1 : ℂ)
  have hw : ∀ w : Fin k → G0R0.DihedralSemidirect N,
      ketBra (ketProd N k d u) w w
        = ∏ j, (if w j = cosetRep N d (u j) then (1 : ℂ) else 0) := by
    intro w
    rw [ketBra_apply, ketProd_apply, prod_conj_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases he : w j = cosetRep N d (u j)
    · simp [ketOf, he]
    · simp [ketOf, he]
  rw [Finset.sum_congr rfl (fun w _ => hw w)]
  exact sum_prod_indicator (fun j => cosetRep N d (u j))

/-- ④ k 副本乘积态 `σ_{d,t}^{⊗k}`：由 `σ_{d,t} = (1/2)Σ_u |⟨d,t+u⟩⟩⟨⟨d,t+u⟩|` 得
`σ^{⊗k} = (1/2^k) Σ_{u : Fin k → Z_2} |x^u⟩⟨x^u|`（直积编码，坐标 `Fin k → D_N`）。 -/
@[nolint unusedArguments] -- Keep the `t` argument for the indexed state interface.
def cosetStateTensor (k : ℕ) (d : ZMod N) (t : ZMod 2) :
    Matrix (Fin k → G0R0.DihedralSemidirect N) (Fin k → G0R0.DihedralSemidirect N) ℂ :=
  ((((2 : ℝ) ^ k : ℝ)⁻¹ : ℝ) : ℂ) •
    ∑ u : Fin k → ZMod 2, ketBra (ketProd N k d u)

lemma cosetStateTensor_eq (k d t) :
    cosetStateTensor N k d t =
      ((((2 : ℝ) ^ k : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ u : Fin k → ZMod 2, ketBra (ketProd N k d u) := rfl

lemma cosetStateTensor_conjTranspose_eq (k d t) :
    (cosetStateTensor N k d t)ᴴ = cosetStateTensor N k d t := by
  rw [cosetStateTensor_eq, Matrix.conjTranspose_smul, star_eq_conj, conj_ofReal,
    Matrix.conjTranspose_sum,
    Finset.sum_congr rfl
      (fun (u : Fin k → ZMod 2) (_ : u ∈ Finset.univ) =>
        ketBra_conjTranspose_eq (ketProd N k d u))]

lemma cosetStateTensor_isHermitian (k d t) : (cosetStateTensor N k d t).IsHermitian :=
  cosetStateTensor_conjTranspose_eq N k d t

lemma cosetStateTensor_posSemidef (k d t) : (cosetStateTensor N k d t).PosSemidef := by
  rw [cosetStateTensor_eq]
  exact PosSemidef_smulR _
    (Matrix.posSemidef_sum Finset.univ
      (fun (u : Fin k → ZMod 2) (_ : u ∈ Finset.univ) => ketBra_posSemidef (ketProd N k d u)))
    (((2 : ℝ) ^ k : ℝ)⁻¹ : ℝ) (by positivity)

lemma cosetStateTensor_trace (k d t) : (cosetStateTensor N k d t).trace = 1 := by
  have hc : (Complex.ofReal ((2 ^ k : ℕ) : ℝ)) ≠ 0 := by
    intro hc
    simp only [ne_eq, Complex.ofReal_eq_zero, Nat.cast_eq_zero] at hc
    exact (pow_ne_zero k (by norm_num)).elim hc
  have htr : (∑ u : Fin k → ZMod 2, ketBra (ketProd N k d u)).trace = ((2 ^ k : ℕ) : ℝ) := by
    rw [Matrix.trace_sum, Finset.sum_congr rfl (fun u _ => ketBra_ketProd_trace N k d u),
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi, ZMod.card 2,
      Finset.prod_const, Finset.card_fin]
    push_cast
    ring
  rw [cosetStateTensor_eq, Matrix.trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul,
    Complex.ofReal_eq_one]
  push_cast
  exact inv_mul_cancel₀ (pow_ne_zero k (by norm_num))

/-- ④ `SampleComplexity N k`：对 k 副本乘积态系综 `{σ_{d,t}^{⊗k}}`，
存在 POVM 使均匀平均判别正确概率 ≥ 2/3。 -/
def SampleComplexity (k : ℕ) : Prop :=
  ∃ M : POVM (ZMod N × ZMod 2) (Fin k → G0R0.DihedralSemidirect N),
    succProb (ZMod N × ZMod 2) (Fin k → G0R0.DihedralSemidirect N) M
      (fun p => cosetStateTensor N k p.1 p.2) ≥ (2 : ℝ) / 3

/-- ④ 样本复杂度 ≤ K：至多 K 个副本即可达到成功概率 ≥ 2/3。 -/
def SampleComplexityAtMost (K : ℕ) : Prop := ∃ k ≤ K, SampleComplexity N k

end Dihedral

end G1R1
