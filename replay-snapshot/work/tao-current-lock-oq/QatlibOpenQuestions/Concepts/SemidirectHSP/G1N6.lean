/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# G1-N6 · Theorem 40″/41″（k 副本联合 PGM）的陈述层形式化

对应任务：R1 路线 `routes/R1-n6n4-completion.md`（Theorem 40″ k 副本精确公式 +
Theorem 41″ 域内最优性 + ν<1 失败方向），基线为 G1T40.lean（单副本 Theorem 40′）。

设定：两分量商群 `Q = ZMod q1 × ZMod q2`，副本数 `k`（笔记记 k_c）。约定：
出现在使用处的 k 一律为显式参数（`rhoStateK … k d`、`avgStateK … k`、
`psuccFormulaK M1 M2 k`、`perHypPhaseK … k d`）；仅由 x 的类型决定的 k 保持隐式
（`sOf M1 M2 x B`、`etaK M1 M2 x s`、`cosetKetK c1 c2 M1 M2 x d`）。
k 副本联合基指标 `N6Idx = (Fin k → Q) × (Fin k → Fin m)`（k 个 x-块标号 ×
k 个 b-寄存器构型），联合移动和 `sOf M1 M2 x B = ∑_r wOf M1 M2 (x r) (B r)`
（逐分量 mod，R1-n6n4 §2 的 `s(B) = ∑_r x^{(r)} ∘ M_t^{(b_r)}`）。

内容（全部无 sorry）：
1. ① k 副本联合陪集态：`cosetKetK`（联合形式 |φ_{x,k,d}⟩，相位只用联合和
   χ_d(sOf x B)，归一化 1/√(m^k)——引理 E.1 的联合相位积形式）、
   `etaK`（联合纤维计数 η_s^{x,k}）、`rhoStateK`（ρ_d = (q₁q₂)^{-k}∑_x |φ⟩⟨·|，
   Hermitian / PSD / Tr = 1）。
2. ② 平均态 `avgStateK = ∑_d ρ_d`：**消叉项引理 k 副本版（核心）**
   `avgStateK_apply`（矩阵元仅 `i.1 = j.1 ∧ sOf i.1 i.2 = sOf j.1 j.2` 处非零、
   值 `coefK q1 q2 m k` = q₁q₂/((q₁q₂)^k·m^k)；k = 1 时即 G1T40 的 1/m_t）+
   对角形式 `avgStateK_eq_diag`（quad_indicator_sum_dep 依赖模式）。
3. ③ 成功率公式 def `psuccFormulaK`（Theorem 40″ RHS）+
   普适下界 `psuccFormulaK_ge`（S.1：P ≥ 1/(q₁q₂)，已证）。
4. ④ `theorem40K`（perHypPhaseK d = psuccFormulaK，相位成对相消）+
   `perHypPhaseK_d_independent`。
5. ⑤ Theorem 41″ 最优性域谓词 `Theorem41_statement`（仅陈述）。
6. ⑥ ν<1 失败方向谓词 `FailBound_statement`（仅陈述；本 Mathlib 无 Real.log2，
   log₂ 用 `Real.logb 2` 编码，界用 `Real.exp`）。
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Exp
public import QatlibOpenQuestions.Concepts.SemidirectHSP.G1T40

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false

open ComplexOrder ComplexConjugate Complex Matrix Finset G1R1 G1T40

noncomputable section

namespace G1N6

/-! ## 0. 系数与通用小引理 -/

/-- `↑(m^k)` in ℂ = `Complex.ofReal ↑(m^k)`（NatCast ℂ 的展开形式）。 -/
lemma natCast_eq_ofReal (n : ℕ) : ((n : ℕ) : ℂ) = Complex.ofReal ((n : ℕ) : ℝ) := rfl

/-- `((q₁q₂)^k)⁻¹` in ℝ（ρ_d 先验系数的实部）。 -/
abbrev qpMr (q1 q2 k : ℕ) : ℝ := (((((q1 * q2) ^ k : ℕ) : ℝ))⁻¹)

/-- `((q₁q₂)^k)⁻¹` 的 ℂ 版。 -/
abbrev qpMc (q1 q2 k : ℕ) : ℂ := Complex.ofReal (((((q1 * q2) ^ k : ℕ) : ℝ))⁻¹)

/-- `(m^k)⁻¹` 的 ℂ 版。 -/
abbrev nMc (m k : ℕ) : ℂ := Complex.ofReal ((((m ^ k : ℕ) : ℝ))⁻¹)

/-- `1/√(m^k)` 的 ℂ 版（联合陪集态归一化）。 -/
abbrev sqMc (m k : ℕ) : ℂ := Complex.ofReal (Real.sqrt (((m ^ k : ℕ) : ℝ)))⁻¹

/-- `↑(q₁q₂)` in ℂ（与 `sum_pairing` 输出同形）。 -/
abbrev qmc (q1 q2 : ℕ) : ℂ := (((q1 * q2 : ℕ) : ℂ))

/-- **消叉引理系数（闭式）**：`q₁q₂ / ((q₁q₂)^k · m^k)`（k = 1 时即 1/m_t）。 -/
abbrev coefK (q1 q2 m k : ℕ) : ℂ :=
  (((q1 * q2 : ℕ) : ℂ)) / Complex.ofReal ((((q1 * q2) ^ k * m ^ k : ℕ) : ℝ))

/-- **系数恒等式**：`(Q^k)⁻¹·(m^k)⁻¹·Q = coefK`（ℂ 形式；k = 0 亦成立）。 -/
lemma coeffK_eq {q1 q2 m k : ℕ}
    [_nonzeroQ1 : NeZero q1] [_nonzeroQ2 : NeZero q2] [_nonzeroM : NeZero m] :
    qpMc q1 q2 k * nMc m k * qmc q1 q2 = coefK q1 q2 m k := by
  show ((((((q1 * q2) ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      ((((((m ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) * (((q1 * q2 : ℕ) : ℂ))
      = (((q1 * q2 : ℕ) : ℂ)) /
        (((((((q1 * q2) ^ k * m ^ k : ℕ) : ℝ) : ℂ))))
  push_cast
  field_simp

/-- Theorem 40″ 系数 `((q₁q₂)^{k+1}·m^k)⁻¹` in ℝ。 -/
abbrev thmCoef (q1 q2 m k : ℕ) : ℝ :=
  (((((q1 * q2) ^ (k + 1) * m ^ k : ℕ) : ℝ))⁻¹)

/-! ## 1. ① k 副本联合陪集态系综 -/

/-- 全索引：k 个 x-块标号 × k 个 b-寄存器构型（联合基指标）。 -/
abbrev N6Idx (q1 q2 m k : ℕ) : Type :=
  (Fin k → ZMod q1 × ZMod q2) × (Fin k → Fin m)

/-- ① 联合移动和：`sOf M1 M2 x B = ∑_r (x r) ∘ M^{(B r)}`
（R1-n6n4 §2 的 `s(B) := ∑_r x^{(r)} ∘ M_t^{(b_r)}`，逐分量 mod）。 -/
def sOf {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) (B : Fin k → Fin m) : ZMod q1 × ZMod q2 :=
  ∑ r : Fin k, wOf M1 M2 (x r) (B r)

lemma sOf_apply {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) (B : Fin k → Fin m) :
    sOf M1 M2 x B = ∑ r : Fin k, wOf M1 M2 (x r) (B r) := rfl

/-- ① 联合纤维计数 `η_s^{x,k} = |{B : Fin k → Fin m : sOf x B = s}|`
（R1-n6n4 §2 的联合移动和纤维计数）。 -/
def etaK {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) (s : ZMod q1 × ZMod q2) : ℕ :=
  (Finset.univ.filter (fun B : Fin k → Fin m => sOf M1 M2 x B = s)).card

/-- ① 纤维正值判据：`B` 属于纤维 `s` 时 `η_s^{x,k} ≥ 1`。 -/
lemma etaK_pos {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) (s : ZMod q1 × ZMod q2) {B : Fin k → Fin m}
    (hb : sOf M1 M2 x B = s) :
    0 < etaK M1 M2 x s :=
  Finset.card_pos.mpr ⟨B, by simp [hb]⟩

/-- ① k 副本联合陪集态（联合形式）`|φ_{x,k,d}⟩`：
`(1/√(m^k))·χ_d(sOf x B)`（x-块对角：X ≠ x 处为零）。
引理 E.1 的联合形式——相位 `χ_d(sOf x B) = ∏_r χ_d(w(x r, B r))`
（配对的可乘性），此处直接以联合和编码。 -/
def cosetKetK {q1 q2 m : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) {k : ℕ}
    (x : Fin k → ZMod q1 × ZMod q2) (d : ZMod q1 × ZMod q2) : N6Idx q1 q2 m k → ℂ :=
  fun i => if i.1 = x
    then sqMc m k * pairing c1 c2 d (sOf M1 M2 x i.2)
    else 0

lemma cosetKetK_apply {q1 q2 m : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) {k : ℕ}
    (x : Fin k → ZMod q1 × ZMod q2) (d : ZMod q1 × ZMod q2)
    (i : N6Idx q1 q2 m k) :
    cosetKetK c1 c2 M1 M2 x d i
      = if i.1 = x
        then sqMc m k * pairing c1 c2 d (sOf M1 M2 x i.2)
        else 0 := rfl

lemma ketBra_cosetKetK_apply {q1 q2 m : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) {k : ℕ}
    (x : Fin k → ZMod q1 × ZMod q2) (d : ZMod q1 × ZMod q2)
    (i j : N6Idx q1 q2 m k) :
    ketBra (cosetKetK c1 c2 M1 M2 x d) i j
      = if i.1 = x ∧ j.1 = x then
          sqMc m k * pairing c1 c2 d (sOf M1 M2 x i.2) *
          conj (sqMc m k) *
          conj (pairing c1 c2 d (sOf M1 M2 x j.2))
        else 0 := by
  simp only [ketBra_apply, cosetKetK_apply]
  by_cases h1 : i.1 = x
  · by_cases h2 : j.1 = x
    · rw [if_pos h1, if_pos h2, if_pos (And.intro h1 h2), conj_mulD, conj_ofReal]; ring
    · rw [if_pos h1, if_neg h2,
        if_neg (fun hc : i.1 = x ∧ j.1 = x => h2 hc.2),
        map_zero (starRingEnd ℂ), mul_zero]
  · rw [if_neg h1, if_neg (fun hc : i.1 = x ∧ j.1 = x => h1 hc.1), zero_mul]

/-- ① k 副本密度矩阵 `ρ_d = (q₁q₂)^{-k} ∑_{x ∈ Q^k} |φ_{x,k,d}⟩⟨φ_{x,k,d}|`
（R1-n6n4 引理 E.2 的 x-块展开；1/(q₁q₂)^k 为 k 份单副本先验之积；
1/m^k 归一化在 `cosetKetK` 内）。 -/
def rhoStateK {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (k : ℕ)
    (d : ZMod q1 × ZMod q2) :
    Matrix (N6Idx q1 q2 m k) (N6Idx q1 q2 m k) ℂ :=
  qpMc q1 q2 k •
    ∑ x : Fin k → ZMod q1 × ZMod q2, ketBra (cosetKetK c1 c2 M1 M2 x d)

lemma rhoStateK_apply {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (k : ℕ)
    (d : ZMod q1 × ZMod q2) (i j : N6Idx q1 q2 m k) :
    rhoStateK c1 c2 M1 M2 k d i j
      = if i.1 = j.1 then
          qpMc q1 q2 k * sqMc m k * pairing c1 c2 d (sOf M1 M2 i.1 i.2) *
          conj (sqMc m k) *
          conj (pairing c1 c2 d (sOf M1 M2 j.1 j.2))
        else 0 := by
  rw [rhoStateK, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Finset.sum_congr (M := ℂ) rfl
      (fun (x : Fin k → ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) =>
        ketBra_cosetKetK_apply c1 c2 M1 M2 x d i j),
    sum_if_pair]
  by_cases h : i.1 = j.1
  · split
    · simp only [h]; ring
    · exact absurd h (by assumption)
  · simp only [if_neg h, mul_zero]

lemma rhoStateK_conjTranspose_eq {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) (d : ZMod q1 × ZMod q2) :
    (rhoStateK c1 c2 M1 M2 k d)ᴴ = rhoStateK c1 c2 M1 M2 k d := by
  rw [rhoStateK, Matrix.conjTranspose_smul, star_eq_conj, conj_ofReal,
    Matrix.conjTranspose_sum,
    Finset.sum_congr rfl
      (fun (x : Fin k → ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) =>
        ketBra_conjTranspose_eq (cosetKetK c1 c2 M1 M2 x d))]

lemma rhoStateK_isHermitian {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) (d : ZMod q1 × ZMod q2) :
    (rhoStateK c1 c2 M1 M2 k d).IsHermitian :=
  rhoStateK_conjTranspose_eq c1 c2 M1 M2 k d

lemma rhoStateK_posSemidef {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) (d : ZMod q1 × ZMod q2) :
    (rhoStateK c1 c2 M1 M2 k d).PosSemidef := by
  rw [rhoStateK]
  exact PosSemidef_smulR _
    (Matrix.posSemidef_sum Finset.univ
      (fun (x : Fin k → ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) =>
        ketBra_posSemidef (cosetKetK c1 c2 M1 M2 x d)))
    (qpMr q1 q2 k) (by positivity)

/-- ① 密度矩阵性：`Tr ρ_d = 1`（联合相位模 1 + 纤维分割 ∑_s η_s = m^k）。 -/
lemma rhoStateK_trace {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) (d : ZMod q1 × ZMod q2) :
    (rhoStateK c1 c2 M1 M2 k d).trace = 1 := by
  have hm : (((m ^ k : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero k (NeZero.ne m))
  have hcq : (((((q1 * q2) ^ k : ℕ) : ℝ))) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero k
      (mul_ne_zero (NeZero.ne q1) (NeZero.ne q2)))
  have hket : ∀ x : Fin k → ZMod q1 × ZMod q2,
      (ketBra (cosetKetK c1 c2 M1 M2 x d)).trace = (1 : ℂ) := by
    intro x
    show (∑ i : N6Idx q1 q2 m k, ketBra (cosetKetK c1 c2 M1 M2 x d) i i) = 1
    have hbv : ∀ B : Fin k → Fin m,
        ketBra (cosetKetK c1 c2 M1 M2 x d) (x, B) (x, B) = nMc m k := by
      intro B
      rw [ketBra_apply, cosetKetK_apply, if_pos rfl, mul_conj_mul_conj,
        sqrt_inv_mul_sqrt_inv' (m ^ k), pairing_mul_conj_self, mul_one]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (M := ℂ) x
      (fun x' _ hx' => ?_) (fun hn => absurd (Finset.mem_univ x) hn)]
    · rw [Finset.sum_congr (M := ℂ) rfl
          (fun (B : Fin k → Fin m) (_ : B ∈ Finset.univ) => hbv B),
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin (k : ℕ),
        Fintype.card_fin (m : ℕ), natCast_eq_ofReal, ← Complex.ofReal_mul,
        Complex.ofReal_eq_one]
      exact mul_inv_cancel₀ hm
    · simp [ketBra_apply, cosetKetK_apply, if_neg hx']
  rw [rhoStateK, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum,
    Finset.sum_congr (M := ℂ) rfl
      (fun (x : Fin k → ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) => hket x),
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_pi,
    Fintype.card_prod, ZMod.card, ZMod.card, Finset.prod_const, Finset.card_fin,
    natCast_eq_ofReal, ← Complex.ofReal_mul, Complex.ofReal_eq_one]
  exact inv_mul_cancel₀ hcq

/-! ## 2. ② 平均态与消叉项引理（核心，k 副本版） -/

/-- ② 平均态 `Σ^{(k)} = ∑_{d ∈ Q} ρ_d`（未归一化；对应 R1-n6n4 §2 (E.3)）。 -/
def avgStateK {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (k : ℕ) :
    Matrix (N6Idx q1 q2 m k) (N6Idx q1 q2 m k) ℂ :=
  ∑ d : ZMod q1 × ZMod q2, rhoStateK c1 c2 M1 M2 k d

/-- **② 消叉项引理（k 副本版，矩阵元形式）**：平均态 `Σ^{(k)} = ∑_d ρ_d` 的
矩阵元只在 `i.1 = j.1 ∧ sOf i.1 i.2 = sOf j.1 j.2` 时非零、值为
`coefK q1 q2 m k` = q₁q₂/((q₁q₂)^k·m^k)——∑_d χ_d(Δ)·conj(χ_d(Δ′)) = q₁q₂[Δ = Δ′]
（引理 B `sum_pairing`）把不同联合纤维 s ≠ s′ 的交叉项全部消去；
联合相位只依赖联合和 sOf（引理 E.1），故消叉与 k 无关、完全复用单分量引理 B。
k = 1 时即 G1T40.avgState_apply（值 1/m_t）。 -/
lemma avgStateK_apply {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (i j : N6Idx q1 q2 m k) :
    avgStateK c1 c2 M1 M2 k i j
      = if i.1 = j.1 ∧ sOf M1 M2 i.1 i.2 = sOf M1 M2 j.1 j.2
        then coefK q1 q2 m k else 0 := by
  show (∑ d : ZMod q1 × ZMod q2, rhoStateK c1 c2 M1 M2 k d) i j = _
  rw [Matrix.sum_apply, Finset.sum_congr rfl
    (fun (d : ZMod q1 × ZMod q2) (_ : d ∈ Finset.univ) =>
      rhoStateK_apply c1 c2 M1 M2 k d i j)]
  by_cases hxy : i.1 = j.1
  · simp only [if_pos hxy]
    have hm : (0:ℝ) < (((m ^ k : ℕ) : ℝ)) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (pow_ne_zero k (NeZero.ne m)))
    have hcoef : conj (sqMc m k) * sqMc m k = nMc m k := by
      rw [conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj]
      field_simp [Real.mul_self_sqrt hm.le, Real.sqrt_ne_zero'.mpr hm]
      rw [pow_two, Real.mul_self_sqrt hm.le]
    have hterm : ∀ d : ZMod q1 × ZMod q2,
        qpMc q1 q2 k * sqMc m k * pairing c1 c2 d (sOf M1 M2 i.1 i.2) *
          conj (sqMc m k) *
          conj (pairing c1 c2 d (sOf M1 M2 j.1 j.2))
        = qpMc q1 q2 k * nMc m k *
          (pairing c1 c2 d (sOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (sOf M1 M2 j.1 j.2))) := by
      intro d
      rw [← hcoef]; ring
    have hstep1 : (∑ d : ZMod q1 × ZMod q2,
        qpMc q1 q2 k * sqMc m k * pairing c1 c2 d (sOf M1 M2 i.1 i.2) *
          conj (sqMc m k) *
          conj (pairing c1 c2 d (sOf M1 M2 j.1 j.2))
      = (∑ d : ZMod q1 × ZMod q2,
        qpMc q1 q2 k * nMc m k *
          (pairing c1 c2 d (sOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (sOf M1 M2 j.1 j.2))))) :=
      Finset.sum_congr (M := ℂ) rfl
        (fun (d : ZMod q1 × ZMod q2) (_ : d ∈ Finset.univ) => hterm d)
    have hfact : (∑ d : ZMod q1 × ZMod q2,
        qpMc q1 q2 k * nMc m k *
          (pairing c1 c2 d (sOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (sOf M1 M2 j.1 j.2))))
      = qpMc q1 q2 k * nMc m k *
        (∑ d : ZMod q1 × ZMod q2,
          (pairing c1 c2 d (sOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (sOf M1 M2 j.1 j.2)))) :=
      (Finset.mul_sum _ _ _).symm
    refine Eq.trans hstep1 ?_
    rw [hfact, sum_pairing]
    rcases eq_or_ne (sOf M1 M2 i.1 i.2) (sOf M1 M2 j.1 j.2) with hw | hw
    · rw [if_pos hw, if_pos (And.intro hxy hw), coeffK_eq]
    · rw [if_neg hw, mul_zero,
        if_neg (fun hc : i.1 = j.1 ∧ sOf M1 M2 i.1 i.2 = sOf M1 M2 j.1 j.2 => hw hc.2)]
  · simp only [if_neg hxy]
    rw [Finset.sum_eq_zero (fun (d : ZMod q1 × ZMod q2) (_ : d ∈ Finset.univ) => rfl),
      if_neg (fun hc : i.1 = j.1 ∧ sOf M1 M2 i.1 i.2 = sOf M1 M2 j.1 j.2 => hxy hc.1)]

/-- ② 平均态的迹：`Tr Σ^{(k)} = q₁q₂`（每份 ρ_d 迹 1、|Q| 个假设求和）。 -/
lemma avgStateK_trace {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) :
    (avgStateK c1 c2 M1 M2 k).trace = qmc q1 q2 := by
  show (∑ d : ZMod q1 × ZMod q2, rhoStateK c1 c2 M1 M2 k d).trace = _
  rw [Matrix.trace_sum,
    Finset.sum_congr (M := ℂ) rfl
      (fun (d : ZMod q1 × ZMod q2) (_ : d ∈ Finset.univ) =>
        rhoStateK_trace c1 c2 M1 M2 k d),
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
    ZMod.card, ZMod.card]

/-- ② 分组向量 `|x, S_s^{x,k}⟩` 的坐标（`η_s > 0` 时按 1/√η_s 归一化；
`η_s = 0` 时恒零，自动不在支撑里）。 -/
def SWketK {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) (s : ZMod q1 × ZMod q2) : N6Idx q1 q2 m k → ℂ :=
  fun i => if i.1 = x ∧
      i.2 ∈ Finset.univ.filter (fun B : Fin k → Fin m => sOf M1 M2 x B = s)
    then (((((etaK M1 M2 x s : ℕ) : ℝ).sqrt)⁻¹ : ℝ) : ℂ)
    else 0

lemma ketBra_SWketK_apply {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) (s : ZMod q1 × ZMod q2) (i j : N6Idx q1 q2 m k) :
    ketBra (SWketK M1 M2 x s) i j
      = if i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧ sOf M1 M2 x j.2 = s
        then ((((etaK M1 M2 x s : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [ketBra_apply, SWketK, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : i.1 = x ∧ sOf M1 M2 x i.2 = s
  · by_cases h2 : j.1 = x ∧ sOf M1 M2 x j.2 = s
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1.1, h2.1, h1.2, h2.2⟩,
        sqrt_inv_mul_sqrt_inv' (etaK M1 M2 x s)]
    · rw [if_pos h1, if_neg h2,
        if_neg (fun hc : i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧
          sOf M1 M2 x j.2 = s => h2 ⟨hc.2.1, hc.2.2.2⟩),
        map_zero (starRingEnd ℂ), mul_zero]
  · rw [if_neg h1,
      if_neg (fun hc : i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧
        sOf M1 M2 x j.2 = s => h1 ⟨hc.1, hc.2.2.1⟩), zero_mul]

/-- **② 消叉项引理（k 副本版，对角形式）**：
`Σ^{(k)} = coefK · ∑_x ∑_s η_s^{x,k}·|x,S_s^{x,k}⟩⟨x,S_s^{x,k}|`
——交叉项消去后的等价形式（R1-n6n4 (E.3)；η_s = 0 的项恒为零）。
依赖求和变量 x 的指示子条件用 `quad_indicator_sum_dep` 模式。 -/
lemma avgStateK_eq_diag {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) :
    avgStateK c1 c2 M1 M2 k
      = coefK q1 q2 m k •
        ∑ x : Fin k → ZMod q1 × ZMod q2, ∑ s : ZMod q1 × ZMod q2,
          (((etaK M1 M2 x s : ℕ) : ℂ)) • ketBra (SWketK M1 M2 x s) := by
  funext i j
  have hentry : ∀ x : Fin k → ZMod q1 × ZMod q2, ∀ s : ZMod q1 × ZMod q2,
      ((((etaK M1 M2 x s : ℕ) : ℂ)) • ketBra (SWketK M1 M2 x s)) i j
        = if i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧ sOf M1 M2 x j.2 = s
          then (1 : ℂ) else 0 := by
    intro x s
    rw [Matrix.smul_apply, smul_eq_mul, ketBra_SWketK_apply]
    by_cases h1 : i.1 = x ∧ sOf M1 M2 x i.2 = s
    · by_cases h2 : j.1 = x ∧ sOf M1 M2 x j.2 = s
      · have hwpos : 0 < etaK M1 M2 x s := etaK_pos M1 M2 x s h1.2
        rw [if_pos ⟨h1.1, h2.1, h1.2, h2.2⟩, if_pos ⟨h1.1, h2.1, h1.2, h2.2⟩]
        exact cast_mul_cast_inv (etaK M1 M2 x s) (Nat.ne_of_gt hwpos)
      · rw [if_neg (fun hc : i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧
          sOf M1 M2 x j.2 = s => h2 ⟨hc.2.1, hc.2.2.2⟩),
          if_neg (fun hc : i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧
          sOf M1 M2 x j.2 = s => h2 ⟨hc.2.1, hc.2.2.2⟩), mul_zero]
    · rw [if_neg (fun hc : i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧
        sOf M1 M2 x j.2 = s => h1 ⟨hc.1, hc.2.2.1⟩),
        if_neg (fun hc : i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧
        sOf M1 M2 x j.2 = s => h1 ⟨hc.1, hc.2.2.1⟩), mul_zero]
  rw [avgStateK_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.sum_apply, hentry]
  by_cases hij : i.1 = j.1
  · rcases eq_or_ne (sOf M1 M2 i.1 i.2) (sOf M1 M2 j.1 j.2) with hw | hw
    · have hC : i.1 = i.1 ∧ sOf M1 M2 i.1 i.2 = sOf M1 M2 i.1 j.2 :=
        ⟨rfl, hw.trans (congrArg (fun x => sOf M1 M2 x j.2) hij).symm⟩
      rw [quad_indicator_sum_dep i.1 j.1 (fun x => sOf M1 M2 x i.2)
          (fun x => sOf M1 M2 x j.2),
        ← hij, if_pos hC, if_pos hC, mul_one]
    · rw [quad_indicator_sum_dep i.1 j.1 (fun x => sOf M1 M2 x i.2)
        (fun x => sOf M1 M2 x j.2),
        if_neg (fun hc : i.1 = j.1 ∧ sOf M1 M2 i.1 i.2 = sOf M1 M2 j.1 j.2 => hw hc.2),
        if_neg (by
          intro hc
          exact hw (hc.2.trans (congrArg (fun x => sOf M1 M2 x j.2) hij))),
        mul_zero]
  · rw [quad_indicator_sum_dep i.1 j.1 (fun x => sOf M1 M2 x i.2)
      (fun x => sOf M1 M2 x j.2),
      if_neg (fun hc : i.1 = j.1 ∧ sOf M1 M2 i.1 i.2 = sOf M1 M2 j.1 j.2 => hij hc.1),
      if_neg (fun hc : i.1 = j.1 ∧ sOf M1 M2 i.1 i.2 = sOf M1 M2 i.1 j.2 => hij hc.1),
      mul_zero]

/-- ② 纤维分割：`∑_s η_s^{x,k} = m^k`（每个 b-构型恰属一个联合纤维）。 -/
lemma sum_etaK_eq_card {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) :
    (∑ s : ZMod q1 × ZMod q2, etaK M1 M2 x s) = m ^ k := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin k → Fin m)))
    (t := (Finset.univ : Finset (ZMod q1 × ZMod q2))) (g := sOf M1 M2 x)
  simp at h
  simpa [etaK] using h

/-! ## 3. ③ 成功率公式（def）与普适下界 -/

/-- ③ 单个 (x, s) 的 `√η_s^{x,k}`。 -/
def sqrtEtaK {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) (s : ZMod q1 × ZMod q2) : ℝ :=
  Real.sqrt ((etaK M1 M2 x s : ℕ) : ℝ)

/-- ③ 单个 x-向量块的 `∑_s √η_s^{x,k}`。 -/
def sqrtSumK {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) {k : ℕ}
    (x : Fin k → ZMod q1 × ZMod q2) : ℝ :=
  ∑ s : ZMod q1 × ZMod q2, sqrtEtaK M1 M2 x s

/-- ③ **Theorem 40″ 成功率公式**（RHS，R1-n6n4 §3）：
`P^{(k)} = ((q₁q₂)^{k+1}·m^k)^{-1}·∑_{x ∈ Q^k}(∑_s √η_s^{x,k})²`
（η_s = 0 的项由 √0 = 0 自动不计入；求和指标空间为联合 Fourier 标号空间
Q^k——多副本情形的结构要点，R1-n6n4 §3 推导史注）。 -/
def psuccFormulaK {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (k : ℕ) : ℝ :=
  thmCoef q1 q2 m k *
    ∑ x : Fin k → ZMod q1 × ZMod q2, (sqrtSumK M1 M2 x) ^ 2

/-- ③ 可做部分：`(∑_s √η_s)² ≥ ∑_s η_s`。 -/
lemma sqrtSumK_sq_ge_sum_eta {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) {k : ℕ}
    (x : Fin k → ZMod q1 × ZMod q2) :
    (sqrtSumK M1 M2 x) ^ 2
      ≥ (∑ s : ZMod q1 × ZMod q2, ((etaK M1 M2 x s : ℕ) : ℝ)) := by
  have h1 : ∀ s : ZMod q1 × ZMod q2, sqrtEtaK M1 M2 x s ≤ sqrtSumK M1 M2 x :=
    fun s => Finset.single_le_sum (f := fun s => sqrtEtaK M1 M2 x s)
      (fun s (_ : s ∈ Finset.univ) => Real.sqrt_nonneg _) (Finset.mem_univ s)
  have hnn : ∀ s : ZMod q1 × ZMod q2, (0 : ℝ) ≤ sqrtEtaK M1 M2 x s :=
    fun s => Real.sqrt_nonneg _
  have hsumnn : (0 : ℝ) ≤ sqrtSumK M1 M2 x :=
    Finset.sum_nonneg (fun s (_ : s ∈ Finset.univ) => Real.sqrt_nonneg _)
  calc (sqrtSumK M1 M2 x) ^ 2
      = sqrtSumK M1 M2 x * ∑ s : ZMod q1 × ZMod q2, sqrtEtaK M1 M2 x s := by
        rw [sqrtSumK, pow_two]
    _ = ∑ s : ZMod q1 × ZMod q2, sqrtSumK M1 M2 x * sqrtEtaK M1 M2 x s :=
        Finset.mul_sum _ _ _
    _ ≥ ∑ s : ZMod q1 × ZMod q2, sqrtEtaK M1 M2 x s * sqrtEtaK M1 M2 x s :=
        Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) =>
          mul_le_mul (h1 s) (le_refl _) (hnn s) (hsumnn))
    _ = ∑ s : ZMod q1 × ZMod q2, ((etaK M1 M2 x s : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl (fun s (_ : s ∈ Finset.univ) => ?_)
        have hs : sqrtEtaK M1 M2 x s * sqrtEtaK M1 M2 x s
            = ((etaK M1 M2 x s : ℕ) : ℝ) := by
          show Real.sqrt (((etaK M1 M2 x s : ℕ) : ℝ))
              * Real.sqrt (((etaK M1 M2 x s : ℕ) : ℝ)) = ((etaK M1 M2 x s : ℕ) : ℝ)
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        rw [hs]

/-- ③ **普适下界（S.1）**：`P^{(k)} ≥ 1/(q₁q₂)`，对一切 k、一切实例
（(∑√η)² ≥ ∑η = m^k 逐块成立；R1-n6n4 §6 (S.1)）。 -/
lemma psuccFormulaK_ge {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) :
    psuccFormulaK M1 M2 k ≥ (((q1 * q2 : ℕ) : ℝ))⁻¹ := by
  have hQ : (((q1 * q2 : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne q1) (NeZero.ne q2))
  have hM : (((m : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hMM : (((m : ℕ) : ℝ) ^ k) ≠ 0 := pow_ne_zero k hM
  have hcard : (Fintype.card (Fin k → ZMod q1 × ZMod q2) : ℕ) = (q1 * q2) ^ k := by
    rw [Fintype.card_pi, Fintype.card_prod, ZMod.card, ZMod.card, Finset.prod_const,
      Finset.card_fin]
  have hsum : ((((((q1 * q2) ^ k * m ^ k : ℕ) : ℝ))))
      ≤ (∑ x : Fin k → ZMod q1 × ZMod q2, (sqrtSumK M1 M2 x) ^ 2) := by
    have h1 : (∑ x : Fin k → ZMod q1 × ZMod q2, (((m ^ k : ℕ) : ℝ)))
        = ((Fintype.card (Fin k → ZMod q1 × ZMod q2) : ℕ) : ℝ) * (((m ^ k : ℕ) : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have h2 : ((((((q1 * q2) ^ k * m ^ k : ℕ) : ℝ))))
        = (∑ x : Fin k → ZMod q1 × ZMod q2, (((m ^ k : ℕ) : ℝ))) := by
      rw [h1, hcard, ← Nat.cast_mul]
    have helem : ∀ x : Fin k → ZMod q1 × ZMod q2,
        ((m ^ k : ℕ) : ℝ) ≤ (sqrtSumK M1 M2 x) ^ 2 := by
      intro x
      rw [← sum_etaK_eq_card M1 M2 x, Nat.cast_sum]
      exact sqrtSumK_sq_ge_sum_eta M1 M2 x
    rw [h2]
    exact Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => helem x)
  calc psuccFormulaK M1 M2 k
      = thmCoef q1 q2 m k * ∑ x : Fin k → ZMod q1 × ZMod q2, (sqrtSumK M1 M2 x) ^ 2 :=
        rfl
    _ ≥ thmCoef q1 q2 m k * ((((((q1 * q2) ^ k * m ^ k : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≥ (((q1 * q2 : ℕ) : ℝ))⁻¹ := by
        have hkey : ∀ (Q M : ℝ), Q ≠ 0 → M ≠ 0 → ∀ k : ℕ,
            (Q ^ (k + 1) * M ^ k)⁻¹ * (M ^ k * Q ^ k) = Q⁻¹ := by
          intro Q M hQ hM k
          rw [mul_inv, mul_assoc ((Q ^ (k + 1))⁻¹) ((M ^ k)⁻¹) (M ^ k * Q ^ k),
            ← mul_assoc (M ^ k)⁻¹ (M ^ k) (Q ^ k),
            inv_mul_cancel₀ (pow_ne_zero k hM), one_mul,
            pow_succ, mul_inv, mul_right_comm ((Q ^ k)⁻¹) (Q⁻¹) (Q ^ k),
            inv_mul_cancel₀ (pow_ne_zero k hQ), one_mul]
        have hcoef : (thmCoef q1 q2 m k)
            = ((((q1 * q2 : ℕ) : ℝ) ^ (k + 1) * (((m : ℕ) : ℝ) ^ k))⁻¹) := by
          simp only [thmCoef]
          push_cast
          rfl
        have hx : ((((((q1 * q2) ^ k * m ^ k : ℕ) : ℝ))))
            = (((m : ℕ) : ℝ) ^ k * (((q1 * q2 : ℕ) : ℝ) ^ k)) := by
          push_cast
          ring
        rw [hcoef, hx, hkey (((q1 * q2 : ℕ) : ℝ)) (((m : ℕ) : ℝ)) hQ hM k]

/-! ## 4. ④ d-无关引理（Theorem 40″ 核心） -/

/-- ④ 逐假设成功率的相位显式编码（tr(E_d ρ_d) 的展开，R1-n6n4 §3 证明）：
`χ_d(s−t)·conj(χ_d(s−t))·√(η_s η_t)` 逐项求和。 -/
def perHypPhaseK {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) (d : ZMod q1 × ZMod q2) : ℝ :=
  thmCoef q1 q2 m k *
    ∑ x : Fin k → ZMod q1 × ZMod q2, ∑ s : ZMod q1 × ZMod q2, ∑ t : ZMod q1 × ZMod q2,
      (pairing c1 c2 d (s - t) * conj (pairing c1 c2 d (s - t))).re *
        Real.sqrt (((etaK M1 M2 x s : ℕ) * (etaK M1 M2 x t : ℕ) : ℕ) : ℝ)

/-- **④ Theorem 40″**：逐假设成功率等于 d-无关的公式
（相位 `χ_d(s−t)·conj(χ_d(s−t)) = χ_d(0) = 1` 成对相消，
`∑_{s,t} √(η_s η_t) = (∑_s √η_s)²`）。 -/
theorem theorem40K {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) (d : ZMod q1 × ZMod q2) :
    perHypPhaseK c1 c2 M1 M2 k d = psuccFormulaK M1 M2 k := by
  have hx : ∀ x : Fin k → ZMod q1 × ZMod q2,
      (∑ s : ZMod q1 × ZMod q2, ∑ t : ZMod q1 × ZMod q2,
        (pairing c1 c2 d (s - t) * conj (pairing c1 c2 d (s - t))).re *
          Real.sqrt (((etaK M1 M2 x s : ℕ) * (etaK M1 M2 x t : ℕ) : ℕ) : ℝ))
      = (sqrtSumK M1 M2 x) ^ 2 := by
    intro x
    have h2 : ∀ s : ZMod q1 × ZMod q2,
        (∑ t : ZMod q1 × ZMod q2,
          (pairing c1 c2 d (s - t) * conj (pairing c1 c2 d (s - t))).re *
            Real.sqrt (((etaK M1 M2 x s : ℕ) * (etaK M1 M2 x t : ℕ) : ℕ) : ℝ))
        = Real.sqrt ((etaK M1 M2 x s : ℕ) : ℝ) * (sqrtSumK M1 M2 x) := by
      intro s
      rw [sqrtSumK, Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl
        (fun (t : ZMod q1 × ZMod q2) (_ : t ∈ Finset.univ) => ?_)
      rw [show pairing c1 c2 d (s - t) * conj (pairing c1 c2 d (s - t)) = (1 : ℂ)
          from pairing_mul_conj_self c1 c2 d (s - t), Complex.one_re, one_mul,
        Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
      simp only [sqrtEtaK]
    rw [Finset.sum_congr (M := ℝ) rfl (fun s (_ : s ∈ Finset.univ) => h2 s),
      ← Finset.sum_mul, sqrtSumK, pow_two]
    exact mul_comm (∑ s : ZMod q1 × ZMod q2, sqrtEtaK M1 M2 x s) (sqrtSumK M1 M2 x)
  rw [perHypPhaseK, psuccFormulaK]
  congr 1
  refine Finset.sum_congr (M := ℝ) rfl
    (fun (x : Fin k → ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) => hx x)

/-- Theorem 40″ 的陈述打包（谓词形式）。 -/
def Theorem40K_statement {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) : Prop :=
  ∀ d : ZMod q1 × ZMod q2, perHypPhaseK c1 c2 M1 M2 k d = psuccFormulaK M1 M2 k

theorem theorem40K' {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) :
    Theorem40K_statement c1 c2 M1 M2 k := fun d => theorem40K c1 c2 M1 M2 k d

/-- **④ d-无关引理**：逐假设成功率与假设 d 无关（Theorem 40″「且与 d 无关」）。 -/
theorem perHypPhaseK_d_independent {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (d d' : ZMod q1 × ZMod q2) :
    perHypPhaseK c1 c2 M1 M2 k d = perHypPhaseK c1 c2 M1 M2 k d' := by
  rw [theorem40K c1 c2 M1 M2 k d, theorem40K c1 c2 M1 M2 k d']

/-! ## 5. ⑤⑥ Theorem 41″ 最优性域谓词与 ν<1 失败方向谓词（仅陈述） -/

/-- ⑤ Theorem 41″ 的最优性域条件：`m_t^k ≤ (q₁q₂)²`（密度 ν ≤ 2）。 -/
def OptimalityDomain (q1 q2 m k : ℕ) : Prop := m ^ k ≤ (q1 * q2) ^ 2

/-- **⑤ Theorem 41″（仅陈述，不证内部 YKL 分析）**：若 `m^k ≤ (q₁q₂)²`，则
联合 PGM 是区分系 `{ρ_d = σ_d^{(k)}}_d` 的最优测量——存在 POVM 达到
`psuccFormulaK` 且支配一切 POVM。
完整证明需 YKL (i)（一切 k：块内 E_d 以 λ_x = ∑_s √η_s 本征化秩一态 |γ_d^x⟩）
与 (ii)（域内：λ_x·Q ≥ m^k 的逐块半正定），R1-n6n4 §4。 -/
def Theorem41_statement {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) (_hdom : m ^ k ≤ (q1 * q2) ^ 2) : Prop :=
  ∃ M : POVM (ZMod q1 × ZMod q2) (N6Idx q1 q2 m k),
    succProb (ZMod q1 × ZMod q2) (N6Idx q1 q2 m k) M
        (fun d => rhoStateK c1 c2 M1 M2 k d) = psuccFormulaK M1 M2 k ∧
    ∀ M' : POVM (ZMod q1 × ZMod q2) (N6Idx q1 q2 m k),
      succProb (ZMod q1 × ZMod q2) (N6Idx q1 q2 m k) M'
          (fun d => rhoStateK c1 c2 M1 M2 k d)
        ≤ succProb (ZMod q1 × ZMod q2) (N6Idx q1 q2 m k) M
            (fun d => rhoStateK c1 c2 M1 M2 k d)

/-- ⑥ 密度：`ν = k·log₂(m_t) / log₂(q₁q₂)`（R1-n6n4 §0.3 / 系 F′；
本 Mathlib 无 `Real.log2`，用 `Real.logb 2`）。 -/
def nuDensity (m k q1 q2 : ℕ) : ℝ :=
  ((k : ℝ) * Real.logb 2 (((m : ℕ) : ℝ))) / Real.logb 2 ((((q1 * q2 : ℕ) : ℝ)))

/-- ⑥ 失败界 RHS：`2^{-(1-ν)·log₂(q₁q₂)}`（以 `Real.exp` 编码）。 -/
def failBoundRHS (m k q1 q2 : ℕ) : ℝ :=
  Real.exp (-((1 - nuDensity m k q1 q2) *
    Real.logb 2 ((((q1 * q2 : ℕ) : ℝ)))) * Real.log 2)

/-- **⑥ 系 F′（ν<1 失败方向，仅陈述，不证）**：若 `ν < 1`，则对任意测量
（含最优），联合区分 `{ρ_d}_d` 的成功概率 ≤ `2^{-(1-ν)·log₂(q₁q₂)}`——
log₂(q₁q₂) 的指数小；Ω(log|Q|) 份陪集态是常数成功的必要条件。
证明链：Theorem 41″（最优性，ν<1 ⊂ ν≤2）+ Theorem 40″ + Cauchy–Schwarz
（支撑基数 ≤ min(m^k, q₁q₂)），R1-n6n4 §5 命题 F/系 F′。 -/
def FailBound_statement {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) : Prop :=
  nuDensity m k q1 q2 < 1 → ∀ M : POVM (ZMod q1 × ZMod q2) (N6Idx q1 q2 m k),
    succProb (ZMod q1 × ZMod q2) (N6Idx q1 q2 m k) M
        (fun d => rhoStateK c1 c2 M1 M2 k d)
      ≤ failBoundRHS m k q1 q2

end G1N6
