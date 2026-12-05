/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# G6 · 定理 A 代数骨架的 Lean 机检（G0 → G1 → G2 → 合成）

对应 `lean/COVERAGE.md` §7 的缺口 G0/G1/G2，以及 §4.2 的引理表（M.1 / R / J）。

本文件**只新增**，不改任何既有 `.lean`。内容（零 sorry）：

- **G1（Rényi–LSE 下界）** `lse_renyi`：概率分布 `p : ι → ℝ`（`p ≥ 0`、`Σp = 1`）满足
  `(Σ √p)² · Σ p² ≥ 1`，即 `(Σ√p)² ≥ 1/coll`。
  证明路线：两次 Cauchy–Schwarz（`sum_sq_le_sum_mul_sum_of_sq_le_mul`），
  取 `s = √p`：`(Σp)² ≤ (Σ√p)(Σ p√p)` 与 `(Σ p√p)² ≤ (Σp)(Σp²)`，相乘即得。
  （不用分数次幂：`p^{3/2}` 一律写成 `p·√p`。）
- **G2（调和–算术 / Jensen）** `harm_mean_ge`：`f > 0` 上
  `(1/|ι|) Σ 1/f ≥ 1/((1/|ι|) Σ f)`，由 Titu/Engel（`sq_sum_div_le_sum_sq_div`）一步得到。
- **G0（折叠成功率恒等式）** `foldSucc_eq`：在 `G4Interface` 的折叠模型下
  `tr(E_d σ_d) = (c/|Q|) · Σ_x (Σ_w √η_{x,w})²`。
- **合成（定理 A 的折叠/抽象版）** `theoremA_abstract`：
  `P = (1/|Q|)Σ_x (Σ√p_x)²`、`Σ_u ρ_u^k = Σ_x coll_x` ⟹ `P ≥ 1/Σ_u ρ_u^k`
  （需要一条显式的规模假设 `|X|² ≥ |Q|`，见 `hcard`；论文中 `X = Q` 故成立）。
  `theoremA_abstract'` 是任务书原始形式（`hcoll` 两侧都乘 `1/|Q|`），由前者一行得到。
- **依赖注记**：`G4Interface` 在仓库里没有 `.olean`，编译本文件前须先把
  `G4Interface.lean` 编到 `/tmp` 并把它加入 `LEAN_PATH`（见日志）。
-/

module

public import QatlibOpenQuestions.Concepts.SemidirectHSP.G4Interface
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Matrix Complex

noncomputable section

namespace G6

/-! ## G1 · Rényi–LSE 下界 `(Σ√p)² · Σp² ≥ 1` -/

/-- **G1（辅助）**：`(Σ p)² ≤ (Σ √p) · (Σ p·√p)`（Cauchy–Schwarz，`r = p`、`f = √p`、`g = p√p`）。 -/
theorem sq_sum_le_sqrt_mul {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i) ^ 2 ≤ (∑ i, Real.sqrt (p i)) * ∑ i, p i * Real.sqrt (p i) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ) (r := p)
    (f := fun i => Real.sqrt (p i)) (g := fun i => p i * Real.sqrt (p i))
    (fun i _ => Real.sqrt_nonneg _)
    (fun i _ => mul_nonneg (hp i) (Real.sqrt_nonneg _))
    (fun i _ => by
      show p i ^ 2 ≤ Real.sqrt (p i) * (p i * Real.sqrt (p i))
      rw [show Real.sqrt (p i) * (p i * Real.sqrt (p i)) = p i * Real.sqrt (p i) ^ 2 by ring,
        Real.sq_sqrt (hp i)]
      exact le_of_eq (by ring))
  simpa using h

/-- **G1（辅助）**：`(Σ p√p)² ≤ (Σ p) · (Σ p²)`（Cauchy–Schwarz，`r = p√p`、`f = p`、`g = p²`）。 -/
theorem sqrt_mul_sq_le_sq {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * Real.sqrt (p i)) ^ 2 ≤ (∑ i, p i) * ∑ i, p i ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (r := fun i => p i * Real.sqrt (p i)) (f := p) (g := fun i => p i ^ 2)
    (fun i _ => hp i) (fun i _ => sq_nonneg _)
    (fun i _ => by
      show (p i * Real.sqrt (p i)) ^ 2 ≤ p i * p i ^ 2
      rw [mul_pow, Real.sq_sqrt (hp i)]
      exact le_of_eq (by ring))
  simpa using h

/-- **G1 · Rényi–LSE 下界**（`H_{1/2} ≥ H_2` 的有限和形式）：
概率分布 `p`（`p ≥ 0`、`Σp = 1`）满足 `(Σ √p)² · (Σ p²) ≥ 1`。 -/
theorem lse_renyi {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    1 ≤ (∑ i, Real.sqrt (p i)) ^ 2 * ∑ i, p i ^ 2 := by
  have h1 := sq_sum_le_sqrt_mul p hp
  have h2 := sqrt_mul_sq_le_sq p hp
  have hA : 0 ≤ ∑ i, Real.sqrt (p i) :=
    Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  have hB : 0 ≤ ∑ i, p i * Real.sqrt (p i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Real.sqrt_nonneg _))
  have hAB : (1 : ℝ) ≤ (∑ i, Real.sqrt (p i)) * ∑ i, p i * Real.sqrt (p i) := by
    have : (∑ i, p i) ^ 2 = 1 := by rw [hsum]; norm_num
    linarith [h1]
  have hB2 : (∑ i, p i * Real.sqrt (p i)) ^ 2 ≤ ∑ i, p i ^ 2 := by
    simpa [hsum] using h2
  have hAB0 : (0 : ℝ) ≤ (∑ i, Real.sqrt (p i)) * ∑ i, p i * Real.sqrt (p i) :=
    le_trans zero_le_one hAB
  have hsq : (1 : ℝ) ≤ ((∑ i, Real.sqrt (p i)) * ∑ i, p i * Real.sqrt (p i)) ^ 2 := by
    nlinarith [hAB, hAB0, sq_nonneg ((∑ i, Real.sqrt (p i)) * ∑ i, p i * Real.sqrt (p i) - 1)]
  calc (1 : ℝ) ≤ ((∑ i, Real.sqrt (p i)) * ∑ i, p i * Real.sqrt (p i)) ^ 2 := hsq
    _ = (∑ i, Real.sqrt (p i)) ^ 2 * (∑ i, p i * Real.sqrt (p i)) ^ 2 := by ring
    _ ≤ (∑ i, Real.sqrt (p i)) ^ 2 * ∑ i, p i ^ 2 :=
      mul_le_mul_of_nonneg_left hB2 (sq_nonneg _)

/-- G1 的等价常用形式：`(Σ√p)² ≥ 1 / Σp²`。 -/
theorem lse_renyi' {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (hcoll : 0 < ∑ i, p i ^ 2) :
    (∑ i, Real.sqrt (p i)) ^ 2 ≥ ((∑ i, p i ^ 2))⁻¹ := by
  have h := lse_renyi p hp hsum
  rw [ge_iff_le, inv_eq_one_div, div_le_iff₀ hcoll]
  linarith [h]

/-! ## G2 · 调和–算术平均（Jensen） -/

/-- **G2**：`(1/|ι|) Σ 1/f ≥ 1 / ((1/|ι|) Σ f)`，`f > 0`。Titu/Engel 一步。 -/
theorem harm_mean_ge {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ((Fintype.card ι : ℝ))⁻¹ * ∑ i, (f i)⁻¹
      ≥ 1 / (((Fintype.card ι : ℝ))⁻¹ * ∑ i, f i) := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
  have hS : 0 < ∑ i, f i :=
    Finset.sum_pos (fun i _ => hf i) Finset.univ_nonempty
  -- Titu：`n² / S ≤ Σ 1/f`
  have hmain : (Fintype.card ι : ℝ) ^ 2 / (∑ i, f i) ≤ ∑ i, (f i)⁻¹ := by
    have h := Finset.sq_sum_div_le_sum_sq_div (Finset.univ) (fun _ : ι => (1 : ℝ))
      (g := fun i => f i) (fun i _ => hf i)
    simpa [Finset.sum_const, Nat.cast_ofNat] using h
  -- 乘法形式：`n * n ≤ (Σ 1/f) * S`
  have h2 : (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)
      ≤ (∑ i, (f i)⁻¹) * ∑ i, f i := by
    have h := (div_le_iff₀ hS).1 hmain
    linarith [h]
  -- `1 / (n⁻¹ S) = n / S`
  have hkey : 1 / (((Fintype.card ι : ℝ))⁻¹ * ∑ i, f i)
      = (Fintype.card ι : ℝ) / ∑ i, f i := by
    field_simp
  rw [hkey, ge_iff_le, div_le_iff₀ hS]
  have heq : ((Fintype.card ι : ℝ))⁻¹ * (∑ i, (f i)⁻¹) * (∑ i, f i)
      = ((∑ i, (f i)⁻¹) * ∑ i, f i) / (Fintype.card ι : ℝ) := by
    rw [div_eq_inv_mul]
    ring
  rw [heq, le_div_iff₀ hn]
  linarith [h2]

/-! ## G0 · 折叠模型的成功率恒等式 `tr(E_d σ_d) = (c/|Q|) Σ_x (Σ_w √η)²` -/

section FoldedTrace

variable {X W ι : Type*} [Fintype X] [DecidableEq X] [Fintype W] [_decidableW : DecidableEq W]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **簿记核心**：左右两个「x-块对角」矩阵之积的迹。
若 `A i j = [i₁=j₁]·a i j`、`B i j = [i₁=j₁]·b i j`（`x`-块对角），则
`tr(A·B) = Σ_x Σ_w Σ_v a (x,w) (x,v) · b (x,v) (x,w)`。 -/
theorem trace_fiber {a b : X × W → X × W → ℂ}
    {A B : Matrix (X × W) (X × W) ℂ}
    (hA : ∀ i j, A i j = if i.1 = j.1 then a i j else 0)
    (hB : ∀ i j, B i j = if i.1 = j.1 then b i j else 0) :
    (A * B).trace = ∑ x : X, ∑ w : W, ∑ v : W, a (x, w) (x, v) * b (x, v) (x, w) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have h1 : ∀ i j : X × W, A i j * B j i = if i.1 = j.1 then a i j * b j i else 0 := by
    intro i j
    rw [hA i j, hB j i]
    by_cases h : i.1 = j.1
    · rw [if_pos h, if_pos h.symm, if_pos h]
    · rw [if_neg h, if_neg (Ne.symm h), if_neg h, zero_mul]
  simp only [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ => ?_))
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'
    simp [Ne.symm hx']
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- **G0 · 折叠模型成功率恒等式**（`COVERAGE.md` 缺口 G0）：
`tr(E_d σ_d) = (c/|Q|) · Σ_x (Σ_w √η_{x,w})²`。
其中 `E_d = foldRoot · σ_d · foldRoot` 是 `G4Interface` 的 PGM 效果算子。 -/
theorem foldSucc_eq (c : ℝ) (κ : ι → W → W → ℂ) (η : X → W → ℝ)
    (hc : 0 < c) (hη : ∀ x w, 0 < η x w)
    (hκ : ∀ w v, ∑ d, κ d w v = if w = v then ((Fintype.card ι : ℕ) : ℂ) else 0)
    (d : ι) (hκ1 : ∀ w v, κ d w v * κ d v w = 1) :
    (G4Interface.pgmEffect (S := ∑ d, G4Interface.foldState (ι := ι) c κ η d)
        (G4Interface.foldRoot hc hη hκ) (G4Interface.foldState (ι := ι) c κ η) d
      * G4Interface.foldState (ι := ι) c κ η d).trace
      = ((c / G4Interface.cardR (ι := ι) : ℝ) : ℂ) *
        ∑ x : X, ((∑ w : W, ((Real.sqrt (η x w) : ℝ) : ℂ)) ^ 2) := by
  -- 1) `E_d` 与 `σ_d` 都是 `x`-块对角的；用 `trace_fiber` 展开迹
  have hA : ∀ i j : X × W,
      G4Interface.pgmEffect (S := ∑ d, G4Interface.foldState (ι := ι) c κ η d)
          (G4Interface.foldRoot hc hη hκ) (G4Interface.foldState (ι := ι) c κ η) d i j
        = if i.1 = j.1 then κ d i.2 j.2 * ((G4Interface.cardR (ι := ι) : ℂ))⁻¹ else 0 :=
    fun i j => G4Interface.foldEffect_apply hc hη hκ d i j
  have hB : ∀ i j : X × W,
      G4Interface.foldState (ι := ι) c κ η d i j
        = if i.1 = j.1 then (c : ℂ) * κ d i.2 j.2 *
            ((Real.sqrt (η i.1 i.2 * η j.1 j.2) : ℝ) : ℂ) else 0 :=
    fun i j => rfl
  rw [trace_fiber hA hB]
  -- 2) 单项恒等式（`κ(w,v)κ(v,w) = 1`，`c` 与 `η` 抵消）
  have hterm : ∀ (x : X) (w v : W),
      (κ d w v * ((G4Interface.cardR (ι := ι) : ℂ))⁻¹) *
        ((c : ℂ) * κ d v w * ((Real.sqrt (η x v * η x w) : ℝ) : ℂ))
      = ((c / G4Interface.cardR (ι := ι) : ℝ) : ℂ) *
        ((Real.sqrt (η x w) * Real.sqrt (η x v) : ℝ) : ℂ) := by
    intro x w v
    have hs : Real.sqrt (η x v * η x w) = Real.sqrt (η x w * η x v) := by rw [mul_comm]
    rw [hs]
    exact G4Interface.foldTerm_eq (ι := ι) (c := c) (κ := κ) (η := η) hc hη d hκ1 x w v
  simp only [hterm]
  -- 3) 提出常数 `c/|Q|`
  simp only [← Finset.mul_sum]
  congr 1
  -- 4) `Σ_w Σ_v √η_w √η_v = (Σ_w √η_w)²`
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [pow_two, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun v _ => ?_))
  push_cast
  ring

end FoldedTrace

/-! ## 合成 · 定理 A 的折叠/抽象版 -/

section Synthesis

/-- **纯实数装配引理**：把「逐 `x` 的 Rényi 下界 + Jensen + 规模关系」合成定理 A 的下界。
这就是定理 A 代数证明的最后三步。 -/
theorem assembly {Q Xc U C P S : ℝ} (hQ : 0 < Q) (hX : 0 < Xc) (hU : 0 < U) (hC : 0 < C)
    (hCU : C = U) (hcard : Q ≤ Xc ^ 2)
    (hA : Q⁻¹ * S ≤ P) (hJ : 1 / (Xc⁻¹ * C) ≤ Xc⁻¹ * S) :
    1 / U ≤ P := by
  -- Jensen 乘上 `Xc`：`Xc²/C ≤ S`
  have h1 : Xc ^ 2 / C ≤ S := by
    have hm := mul_le_mul_of_nonneg_left hJ (le_of_lt hX)
    have e1 : Xc * (Xc⁻¹ * S) = S := by field_simp
    have e2 : Xc * (1 / (Xc⁻¹ * C)) = Xc ^ 2 / C := by
      field_simp
    rw [e2, e1] at hm
    exact hm
  -- 乘上 `Q⁻¹`
  have h2 : Xc ^ 2 / (Q * C) ≤ Q⁻¹ * S := by
    have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr hQ))
    calc Xc ^ 2 / (Q * C) = Q⁻¹ * (Xc ^ 2 / C) := by
          field_simp
      _ ≤ Q⁻¹ * S := hm
  -- 规模关系 `Q ≤ Xc²`：`1/C ≤ Xc²/(Q·C)`
  have h3 : 1 / C ≤ Xc ^ 2 / (Q * C) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hcard, hQ, hC]
  calc 1 / U = 1 / C := by rw [hCU]
    _ ≤ Xc ^ 2 / (Q * C) := h3
    _ ≤ Q⁻¹ * S := h2
    _ ≤ P := hA

/-- **定理 A 的折叠/抽象版**（`draft.md` §4.4 的代数骨架，已机检）。

数据：
- `p x s`：副本 `x` 上的候选概率分布（`p x ·` 概率，即 `p ≥ 0`、`Σ_s p x s = 1`）；
- `ρ u`：平均谱（`u` 跑遍假设群 `Q = ι`），`k` = 副本数；
- `P`：PGM 成功率，由折叠模型 `hP` 给出（`G0` 的 `c = 1/m_t` 归一化后 `c/|Q| = 1/|Q|`）；
- `hcoll`：碰撞 = Parseval 平均谱（引理 M 的乘 `|Q|` 等价形式）；
- `hcard`：`|X|² ≥ |Q|`（论文中 `X = Q`，故成立；见日志的「需要显式规模假设」）。 -/
theorem theoremA_abstract {X ι : Type*} [Fintype X] [Fintype ι] [Nonempty ι] [Nonempty X]
    (p : X → ι → ℝ) (hp : ∀ x s, 0 ≤ p x s) (hnorm : ∀ x, ∑ s, p x s = 1)
    (ρ : ι → ℝ) (k : ℕ) (P : ℝ)
    (hP : P = ((Fintype.card ι : ℝ))⁻¹ * ∑ x, (∑ s, Real.sqrt (p x s)) ^ 2)
    (hcoll : ∑ u, ρ u ^ k = ∑ x, ∑ s, p x s ^ 2)
    (hcard : (Fintype.card ι : ℝ) ≤ ((Fintype.card X : ℝ)) ^ 2)
    (hpos : 0 < ∑ u, ρ u ^ k) :
    P ≥ 1 / ∑ u, ρ u ^ k := by
  set coll : X → ℝ := fun x => ∑ s, p x s ^ 2 with hcolldef
  -- 每个 `coll x` 严格正（概率分布非零，平方和非零）
  have hcollpos : ∀ x, 0 < coll x := by
    intro x
    have hex : ∃ s, 0 < p x s := by
      by_contra h
      have hle : ∀ s, p x s ≤ 0 := fun s => le_of_not_gt (fun hs => h ⟨s, hs⟩)
      have hz : ∀ s, p x s = 0 := fun s => le_antisymm (hle s) (hp x s)
      have h1 := hnorm x
      simp [hz] at h1
    obtain ⟨s, hs⟩ := hex
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨s, Finset.mem_univ _, pow_pos hs 2⟩
  -- hA：逐 `x` 的 Rényi 下界求和
  have hA : ((Fintype.card ι : ℝ))⁻¹ * ∑ x, (1 : ℝ) / coll x ≤ P := by
    rw [hP]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum (fun x _ => ?_)
    have h := lse_renyi' (p := p x) (fun s => hp x s) (hnorm x) (hcollpos x)
    simpa [coll, one_div] using h
  -- hJ：Jensen
  have hJ : 1 / (((Fintype.card X : ℝ))⁻¹ * ∑ x, coll x)
      ≤ ((Fintype.card X : ℝ))⁻¹ * ∑ x, (1 : ℝ) / coll x :=
    by simpa [one_div] using harm_mean_ge coll hcollpos
  -- hCU：碰撞 = Parseval 平均谱（引理 M）
  have hCU : ∑ x, coll x = ∑ u, ρ u ^ k := by
    rw [hcoll]
  have hQ : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ‹Nonempty ι›)
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ‹Nonempty X›)
  have hC : 0 < ∑ x, coll x := Finset.sum_pos (fun x _ => hcollpos x) Finset.univ_nonempty
  have hmain := assembly hQ hX hpos hC hCU hcard hA hJ
  exact hmain

/-- **定理 A（任务书原始形式）**：`hcoll` 直接写成双侧乘 `1/|Q|` 的形式
（与 `theoremA_abstract` 的 `hcoll` 等价，因为 `|Q| > 0`）。 -/
theorem theoremA_abstract' {X ι : Type*} [Fintype X] [Fintype ι] [Nonempty ι] [Nonempty X]
    (p : X → ι → ℝ) (hp : ∀ x s, 0 ≤ p x s) (hnorm : ∀ x, ∑ s, p x s = 1)
    (ρ : ι → ℝ) (k : ℕ) (P : ℝ)
    (hP : P = ((Fintype.card ι : ℝ))⁻¹ * ∑ x, (∑ s, Real.sqrt (p x s)) ^ 2)
    (hcoll : ((Fintype.card ι : ℝ))⁻¹ * ∑ u, ρ u ^ k
             = ((Fintype.card ι : ℝ))⁻¹ * ∑ x, ∑ s, p x s ^ 2)
    (hcard : (Fintype.card ι : ℝ) ≤ ((Fintype.card X : ℝ)) ^ 2)
    (hpos : 0 < ∑ u, ρ u ^ k) :
    P ≥ 1 / ∑ u, ρ u ^ k := by
  have hQne : ((Fintype.card ι : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ‹Nonempty ι›)))
  exact theoremA_abstract p hp hnorm ρ k P hP (mul_left_cancel₀ hQne hcoll) hcard hpos

end Synthesis

end G6
