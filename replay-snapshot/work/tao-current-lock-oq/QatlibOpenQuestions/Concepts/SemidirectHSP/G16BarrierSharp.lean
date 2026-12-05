/-
G16BarrierSharp.lean —— R19 的 Lean 侧：双侧夹逼的锐化 + `horth`/`hconv` 的去条件化

对应：`routes/R19-barrier-sharpening.md`

## A. 去条件化（`horth` / `hconv` 从"显式假设"降为定理）

  * `chiQ` / `chiQ_add` / `chiQ_conj` / `chiQ_mul_conj`
    单分量特征标 `χ_u(s) = ω^{us}`（`ZMod.stdAddChar`，Mathlib 现成对象）。
  * `horth_zmod`  —— **`horth` 成定理**：`∑_s χ_u(s)·conj(χ_v(s)) = q·[u = v]`。
    用 `AddChar.sum_eq_ite`（非平凡特征标求和 = 0），不需要任何新假设。
  * `horth2`      —— 双分量版（`Q = q₁q₂` 上 G7 的 `horth` 就是这个）。
  * `conv_fourier` —— **`hconv` 成定理**：k 重卷积分布的 Fourier 系数 = 逐因子乘积。
    只用一个 `AddChar` 的乘性 + 乘积空间的求和分解（`Fintype.sum_pow`）。

## B. 夹逼的锐化（谱质量形式，Q 只通过 `S = Σ_{u≠0}ρ_u` 进入）

  * `one_sub_le_div`    `P ≥ 1/(1+t)` ⟹ `1 − P ≤ t/(1+t)`（比 G13 的 `≤ t` 更紧）
  * `div_one_add_mono`  `t ≤ t'` ⟹ `t/(1+t) ≤ t'/(1+t')`
  * `sum_pow_le_mul_sum`  `0 ≤ f ≤ a` ⟹ `Σ fᵘⁿ ≤ a^{n−1}·Σ f`（`n ≥ 1`）
  * `sandwich_sharp`    组装：`1 − P ≤ T/(1+T)`，`T = ā^{N−1}·S`

## C. Q 不可去的精确见证（平坦谱族）+ 猜测的反例

  * `flat_fail_eq`      平坦族（m=2, 点集 {0,(1,1)}）的精确值 `1 − P*₁ = (1−1/Q)²`
  * `flat_fail_gt`      `Q ≥ 4` ⟹ `1 − P*₁ > 1/2`（而 `ā = 1/2` 固定 ⟹ 常数必须带 Q）
  * `flat_support_bound` `2^{N+1} ≤ Q` ⟹ `1 − P*_N ≥ 1/2`（N 副本，支撑界）
  * `guess_false`       `(1−ā)ā^{N−1}` 的下界猜测在 Q=2 族上为假（`ā = 1/2`，`1−P*_N = 2^{−(N+1)}`）

零 sorry；公理仅 `propext / Classical.choice / Quot.sound`。
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace G16BarrierSharp

open Finset
open scoped ComplexConjugate

/-! ## A.1 单分量特征标 `χ_u(s) = ω^{u·s}` -/

/-- `χ_u(s) = ω_q^{u·s}`：`ZMod.stdAddChar` 在 `u*s` 处的值。 -/
def chiQ {q : ℕ} [NeZero q] (u s : ZMod q) : ℂ := ZMod.stdAddChar (u * s)

@[simp] lemma chiQ_zero {q : ℕ} [NeZero q] (u : ZMod q) : chiQ u 0 = 1 := by
  simp [chiQ]

@[simp] lemma chiQ_zero_left {q : ℕ} [NeZero q] (s : ZMod q) : chiQ 0 s = 1 := by
  simp [chiQ]

@[simp] lemma chiQ_one {q : ℕ} [NeZero q] (u : ZMod q) : chiQ u 1 = ZMod.stdAddChar u := by
  simp [chiQ]

lemma chiQ_add {q : ℕ} [NeZero q] (u s t : ZMod q) :
    chiQ u (s + t) = chiQ u s * chiQ u t := by
  simp only [chiQ, mul_add, AddChar.map_add_eq_mul]

lemma chiQ_neg {q : ℕ} [NeZero q] (u s : ZMod q) : chiQ u (-s) = (chiQ u s)⁻¹ := by
  simp only [chiQ, mul_neg, AddChar.map_neg_eq_inv]

/-- 共轭 = 负指标：`conj(χ_u(s)) = χ_u(−s)`。 -/
lemma chiQ_conj {q : ℕ} [NeZero q] (u s : ZMod q) :
    conj (chiQ u s) = chiQ u (-s) := by
  have hcoe : chiQ u s = (((ZMod.toCircle (u * s) : Circle)) : ℂ) := rfl
  have h2 : chiQ u (-s) = (((ZMod.toCircle (u * s))⁻¹ : Circle) : ℂ) := by
    show ZMod.stdAddChar (u * (-s)) = _
    rw [show u * (-s) = -(u * s) by ring, AddChar.map_neg_eq_inv]
    rfl
  rw [h2, hcoe, ← Circle.coe_inv_eq_conj]

/-- 相位差分解：`χ_u(s)·conj(χ_v(s)) = χ_{u−v}(s)`。 -/
lemma chiQ_mul_conj {q : ℕ} [NeZero q] (u v s : ZMod q) :
    chiQ u s * conj (chiQ v s) = chiQ (u - v) s := by
  have h1 : chiQ u s * conj (chiQ v s) = chiQ u s / chiQ v s := by
    rw [chiQ_conj, chiQ_neg, div_eq_mul_inv]
  rw [h1, chiQ, chiQ, chiQ, ← AddChar.map_sub_eq_div]
  congr 1
  ring

/-! ## A.2 `horth` 成定理 -/

/-- **`horth`（特征标正交性）**：`∑_s χ_u(s)·conj(χ_v(s)) = q·[u = v]`。
这正是 `G7TheoremAFull.theoremA_full` 的显式假设 `horth` 在 `ZMod q` 上的实例。 -/
theorem horth_zmod {q : ℕ} [NeZero q] (u v : ZMod q) :
    (∑ s : ZMod q, chiQ u s * conj (chiQ v s))
      = if u = v then ((q : ℕ) : ℂ) else 0 := by
  classical
  rw [Finset.sum_congr rfl (fun s (_ : s ∈ Finset.univ) => chiQ_mul_conj u v s)]
  let φ : AddChar (ZMod q) ℂ :=
    { toFun := fun s => chiQ (u - v) s
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun s t => chiQ_add (u - v) s t }
  have hval : ∑ s : ZMod q, chiQ (u - v) s = ∑ s : ZMod q, φ s := rfl
  rw [hval, AddChar.sum_eq_ite φ]
  by_cases huv : u = v
  · have hφ : φ = 0 := by
      ext s
      have hc : u - v = 0 := by simp [huv]
      simp [φ, hc]
    rw [if_pos hφ, if_pos huv, ZMod.card]
  · have hne : φ ≠ 0 := by
      intro h0
      have h1 : chiQ (u - v) 1 = 1 := by
        have := DFunLike.congr_fun h0 (1 : ZMod q)
        simpa [φ] using this
      have h2 : ZMod.stdAddChar (u - v) = 1 := by simpa [chiQ] using h1
      have hc0 : u - v = 0 := by
        apply ZMod.injective_stdAddChar (N := q)
        rw [AddChar.map_zero_eq_one]
        exact h2
      exact huv (sub_eq_zero.mp hc0)
    rw [if_neg hne, if_neg huv]

/-! ## A.3 双分量版（`Q = q₁q₂`，G7 的 `horth` 的实例） -/

/-- 双分量特征标 `χ_{(u₁,u₂)}(s₁,s₂) = χ_{u₁}(s₁)·χ_{u₂}(s₂)`。 -/
def chi2 {q1 q2 : ℕ} [NeZero q1] [NeZero q2]
    (u s : ZMod q1 × ZMod q2) : ℂ := chiQ u.1 s.1 * chiQ u.2 s.2

lemma chi2_zero {q1 q2 : ℕ} [NeZero q1] [NeZero q2] (u : ZMod q1 × ZMod q2) :
    chi2 u 0 = 1 := by
  simp [chi2]

@[simp] lemma chi2_zero_left {q1 q2 : ℕ} [NeZero q1] [NeZero q2]
    (s : ZMod q1 × ZMod q2) : chi2 0 s = 1 := by
  simp [chi2]

@[simp] lemma chi2_fst {q1 q2 : ℕ} [NeZero q1] [NeZero q2] (u : ZMod q1 × ZMod q2) :
    chi2 u (1, 0) = ZMod.stdAddChar u.1 := by simp [chi2]

@[simp] lemma chi2_snd {q1 q2 : ℕ} [NeZero q1] [NeZero q2] (u : ZMod q1 × ZMod q2) :
    chi2 u (0, 1) = ZMod.stdAddChar u.2 := by simp [chi2]

lemma chi2_add {q1 q2 : ℕ} [NeZero q1] [NeZero q2] (u s t : ZMod q1 × ZMod q2) :
    chi2 u (s + t) = chi2 u s * chi2 u t := by
  simp only [chi2, Prod.add_def, chiQ_add]
  ring

lemma chi2_mul_conj {q1 q2 : ℕ} [NeZero q1] [NeZero q2] (u v s : ZMod q1 × ZMod q2) :
    chi2 u s * conj (chi2 v s) = chi2 (u - v) s := by
  simp only [chi2, Prod.sub_def, map_mul]
  rw [show chiQ u.1 s.1 * chiQ u.2 s.2 * (conj (chiQ v.1 s.1) * conj (chiQ v.2 s.2))
      = (chiQ u.1 s.1 * conj (chiQ v.1 s.1)) * (chiQ u.2 s.2 * conj (chiQ v.2 s.2))
      by ring, chiQ_mul_conj, chiQ_mul_conj]

/-- **双分量 `horth`**：`∑_s χ_u(s)·conj(χ_v(s)) = q₁q₂·[u = v]`。
（与 `G1T40.sum_pairing` 同一命题；这里由 `horth_zmod` 的思路直接给。） -/
theorem horth2 {q1 q2 : ℕ} [NeZero q1] [NeZero q2] (u v : ZMod q1 × ZMod q2) :
    (∑ s : ZMod q1 × ZMod q2, chi2 u s * conj (chi2 v s))
      = if u = v then (((q1 * q2 : ℕ)) : ℂ) else 0 := by
  classical
  rw [Finset.sum_congr rfl (fun s (_ : s ∈ Finset.univ) => chi2_mul_conj u v s)]
  let φ : AddChar (ZMod q1 × ZMod q2) ℂ :=
    { toFun := fun s => chi2 (u - v) s
      map_zero_eq_one' := chi2_zero (u - v)
      map_add_eq_mul' := fun s t => chi2_add (u - v) s t }
  have hval : (∑ s : ZMod q1 × ZMod q2, chi2 (u - v) s)
      = ∑ s : ZMod q1 × ZMod q2, φ s := rfl
  rw [hval, AddChar.sum_eq_ite φ]
  by_cases huv : u = v
  · have hφ : φ = 0 := by
      ext s
      have hc : u - v = 0 := by simp [huv]
      simp [φ, hc]
    rw [if_pos hφ, if_pos huv]
    simp [Fintype.card_prod]
  · have hne : φ ≠ 0 := by
      intro h0
      have hA : (u - v).1 = 0 := by
        have h1 : chi2 (u - v) (1, 0) = 1 := by
          have := DFunLike.congr_fun h0 ((1, 0) : ZMod q1 × ZMod q2)
          simpa [φ] using this
        have h2 : ZMod.stdAddChar (u - v).1 = 1 := by simpa using h1
        apply ZMod.injective_stdAddChar (N := q1)
        rw [AddChar.map_zero_eq_one]
        exact h2
      have hB : (u - v).2 = 0 := by
        have h1 : chi2 (u - v) (0, 1) = 1 := by
          have := DFunLike.congr_fun h0 ((0, 1) : ZMod q1 × ZMod q2)
          simpa [φ] using this
        have h2 : ZMod.stdAddChar (u - v).2 = 1 := by simpa using h1
        apply ZMod.injective_stdAddChar (N := q2)
        rw [AddChar.map_zero_eq_one]
        exact h2
      have hz : u - v = 0 := Prod.ext hA hB
      exact huv (sub_eq_zero.mp hz)
    rw [if_neg hne, if_neg huv]

/-! ## A.4 `hconv` 成定理（卷积 ⟹ Fourier 乘积） -/

/-- k 重加性卷积：`conv μ k s = Σ_{a : Fin k → G, Σ_r a_r = s} Π_r μ(a_r)`。 -/
def conv {G : Type*} [AddCommMonoid G] [Fintype G] [DecidableEq G]
    (μ : G → ℂ) (k : ℕ) (s : G) : ℂ :=
  ∑ a : Fin k → G, if (∑ r, a r) = s then ∏ r, μ (a r) else 0

/-- **`hconv`（卷积定理）**：对任意有限加法群 `G` 与任意加法特征标 `ψ`，
`Σ_s conv(μ,k,s)·ψ(s) = (Σ_a μ(a)·ψ(a))^k`。

这是 `G7TheoremAFull.theoremA_full` 的显式假设 `hconv` 的去条件化版本：
取 `p_x =` k 重卷积、`ψ = χ_u`，它就是 `ft(p_x)(u) = Π_r μ̂_{x_r}(u)`。
证明只用 `AddChar.map_add_eq_mul`（乘性）与 `Fintype.sum_pow`（乘积空间分解），
**不需要**群结构、卷积代数或任何额外假设。 -/
theorem conv_fourier {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ψ : AddChar G ℂ) (μ : G → ℂ) (k : ℕ) :
    (∑ s : G, conv μ k s * ψ s) = (∑ a : G, μ a * ψ a) ^ k := by
  classical
  have key : ∀ (t : Finset (Fin k)) (a : Fin k → G),
      ψ (∑ r ∈ t, a r) = ∏ r ∈ t, ψ (a r) := by
    intro t
    induction t using Finset.induction with
    | empty => intro a; simp
    | insert i t hi ih =>
        intro a
        rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
  have hstep : ∀ s : G, conv μ k s * ψ s
      = ∑ a : Fin k → G, (if (∑ r, a r) = s then (∏ r, μ (a r)) * ψ s else 0) := by
    intro s
    rw [conv, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a _ => by rw [ite_mul, zero_mul])
  rw [Finset.sum_congr rfl (fun s (_ : s ∈ Finset.univ) => hstep s), Finset.sum_comm]
  have hinner : ∀ a : Fin k → G,
      (∑ s : G, (if (∑ r, a r) = s then (∏ r, μ (a r)) * ψ s else 0))
        = (∏ r, μ (a r)) * ψ (∑ r, a r) := by
    intro a
    rw [Finset.sum_ite_eq Finset.univ (∑ r, a r)
        (fun s => (∏ r, μ (a r)) * ψ s), if_pos (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => hinner a)]
  have hprod : ∀ a : Fin k → G,
      (∏ r, μ (a r)) * ψ (∑ r, a r) = ∏ r, (μ (a r) * ψ (a r)) := by
    intro a
    rw [key Finset.univ a, Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => hprod a)]
  exact (Fintype.sum_pow (ι := G) (fun a => μ a * ψ a) k).symm

/-! ## B. 夹逼的锐化（算术核） -/

section Sandwich

/-- 右半夹逼的**紧形式**：`P ≥ 1/(1+t)`、`t ≥ 0` ⟹ `1 − P ≤ t/(1+t)`。
（G13 的 `one_sub_inv_le` 只到 `1 − P ≤ t`；这里保留分母，故严格更紧。） -/
theorem one_sub_le_div {P t : ℝ} (ht : 0 ≤ t) (hP : 1 / (1 + t) ≤ P) :
    1 - P ≤ t / (1 + t) := by
  have h1t : 0 < 1 + t := by linarith
  have h : 1 - 1 / (1 + t) = t / (1 + t) := by
    field_simp
    ring
  linarith

/-- `t ↦ t/(1+t)` 在 `[0,∞)` 上单调。 -/
theorem div_one_add_mono {t t' : ℝ} (ht : 0 ≤ t) (h : t ≤ t') :
    t / (1 + t) ≤ t' / (1 + t') := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 + t' := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- **谱求和降阶**：`0 ≤ f u ≤ a` ⟹ `Σ_{u∈s} f u ^ n ≤ a^{n−1}·Σ_{u∈s} f u`（`n ≥ 1`）。
这是把 `(Q−1)ā^N` 换成 `ā^{N−1}·(Σ_{u≠0}ρ_u)` 的唯一一步。 -/
theorem sum_pow_le_mul_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) {a : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hf0 : ∀ u ∈ s, 0 ≤ f u) (hfa : ∀ u ∈ s, f u ≤ a) :
    ∑ u ∈ s, f u ^ n ≤ a ^ (n - 1) * ∑ u ∈ s, f u := by
  have hkey : ∀ u ∈ s, f u ^ n = f u * f u ^ (n - 1) := by
    intro u hu
    rcases n with _ | k
    · omega
    · rw [pow_succ, Nat.succ_sub_one, mul_comm]
  calc ∑ u ∈ s, f u ^ n = ∑ u ∈ s, f u * f u ^ (n - 1) := Finset.sum_congr rfl hkey
    _ ≤ ∑ u ∈ s, f u * a ^ (n - 1) := by
        refine Finset.sum_le_sum ?_
        intro u hu
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf0 u hu) (hfa u hu) _) (hf0 u hu)
    _ = a ^ (n - 1) * ∑ u ∈ s, f u := by
        rw [← Finset.sum_mul]
        ring

/-- 谱质量 ≤ 基数 × 上界：`Σ_{u∈s}ρ_u ≤ |s|·ā`。 -/
theorem sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ) {a : ℝ}
    (hfa : ∀ u ∈ s, f u ≤ a) :
    ∑ u ∈ s, f u ≤ (s.card : ℝ) * a := by
  calc ∑ u ∈ s, f u ≤ ∑ _u ∈ s, a := Finset.sum_le_sum hfa
    _ = (s.card : ℝ) * a := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **定理 R19-B（锐化夹逼，谱质量形式）**。设 `s` 是"非零方向"的集合，
`ρ_u ≤ ā`、`ρ_u ≥ 0`、`N ≥ 1`，且 `P ≥ 1/(1 + Σ_{u∈s}ρ_u^N)`（= 定理 A）。
则
`1 − P ≤ T/(1+T)`，`T := ā^{N−1}·Σ_{u∈s}ρ_u`。

R16-B 的 `(Q−1)ā^N` 是取 `s = Q∖{0}`、`Σρ ≤ (Q−1)ā` 后的特例；本形式在谱稀疏
（`Σρ ≪ (Q−1)ā`）时严格更好，且**不含 Q**。 -/
theorem sandwich_sharp {ι : Type*} (s : Finset ι) (ρ : ι → ℝ) {ā P : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hρ0 : ∀ u ∈ s, 0 ≤ ρ u) (hρā : ∀ u ∈ s, ρ u ≤ ā)
    (hP : 1 / (1 + ∑ u ∈ s, ρ u ^ N) ≤ P) :
    1 - P ≤ (ā ^ (N - 1) * ∑ u ∈ s, ρ u) / (1 + ā ^ (N - 1) * ∑ u ∈ s, ρ u) := by
  have hsum : ∑ u ∈ s, ρ u ^ N ≤ ā ^ (N - 1) * ∑ u ∈ s, ρ u :=
    sum_pow_le_mul_sum s ρ hN hρ0 hρā
  have h0 : (0 : ℝ) ≤ ∑ u ∈ s, ρ u ^ N :=
    Finset.sum_nonneg (fun u hu => pow_nonneg (hρ0 u hu) N)
  calc 1 - P ≤ (∑ u ∈ s, ρ u ^ N) / (1 + ∑ u ∈ s, ρ u ^ N) := one_sub_le_div h0 hP
    _ ≤ (ā ^ (N - 1) * ∑ u ∈ s, ρ u) / (1 + ā ^ (N - 1) * ∑ u ∈ s, ρ u) :=
        div_one_add_mono h0 hsum

/-- **推论（R16-B 的 Q 形式，常数不变但分母变紧）**：
`|s| = Q−1` 时 `1 − P ≤ (Q−1)ā^N/(1+(Q−1)ā^N) ≤ (Q−1)ā^N`。 -/
theorem sandwich_sharp_Q {ι : Type*} (s : Finset ι) (ρ : ι → ℝ) {ā P : ℝ} {N : ℕ}
    (hā : 0 ≤ ā) (hN : 1 ≤ N) (hρ0 : ∀ u ∈ s, 0 ≤ ρ u) (hρā : ∀ u ∈ s, ρ u ≤ ā)
    (hP : 1 / (1 + ∑ u ∈ s, ρ u ^ N) ≤ P) :
    1 - P ≤ ((s.card : ℝ) * ā ^ N) / (1 + (s.card : ℝ) * ā ^ N) := by
  have hsum : ∑ u ∈ s, ρ u ^ N ≤ ā ^ (N - 1) * ∑ u ∈ s, ρ u :=
    sum_pow_le_mul_sum s ρ hN hρ0 hρā
  have hmass : ∑ u ∈ s, ρ u ≤ (s.card : ℝ) * ā := sum_le_card_mul s ρ hρā
  have hpowN : ā ^ N = ā ^ (N - 1) * ā := by
    rw [← pow_succ, Nat.sub_add_cancel hN]
  have haN : ā ^ (N - 1) * ∑ u ∈ s, ρ u ≤ (s.card : ℝ) * ā ^ N := by
    rw [hpowN]
    calc ā ^ (N - 1) * ∑ u ∈ s, ρ u ≤ ā ^ (N - 1) * ((s.card : ℝ) * ā) :=
          mul_le_mul_of_nonneg_left hmass (pow_nonneg hā (N - 1))
      _ = (s.card : ℝ) * (ā ^ (N - 1) * ā) := by ring
  have h0 : (0 : ℝ) ≤ ∑ u ∈ s, ρ u ^ N :=
    Finset.sum_nonneg (fun u hu => pow_nonneg (hρ0 u hu) N)
  calc 1 - P ≤ (∑ u ∈ s, ρ u ^ N) / (1 + ∑ u ∈ s, ρ u ^ N) := one_sub_le_div h0 hP
    _ ≤ ((s.card : ℝ) * ā ^ N) / (1 + (s.card : ℝ) * ā ^ N) :=
        div_one_add_mono h0 (le_trans hsum haN)

end Sandwich

/-! ## C. Q 不可去（平坦谱族）与猜测的反例 -/

section Flat

/-- 平坦族的精确失败率：`1 − P*₁ = 1 − (2/Q − 1/Q²) = (1 − 1/Q)²`。
（`m = 2`、点集 `{0,(1,1)}`：`x = 0` 给 `F = 1`，其余 `Q−1` 个 `x` 给 `F = 2`。） -/
theorem flat_fail_eq {Q : ℝ} (hQ : Q ≠ 0) :
    1 - (2 / Q - 1 / Q ^ 2) = (1 - 1 / Q) ^ 2 := by
  field_simp
  ring

/-- `Q ≥ 4` 时平坦族的失败率 > 1/2，而 `ā = 1/2` 固定。 -/
theorem flat_fail_gt_half {Q : ℝ} (hQ : 4 ≤ Q) :
    (1 : ℝ) / 2 < 1 - (2 / Q - 1 / Q ^ 2) := by
  have hQ0 : Q ≠ 0 := by linarith
  rw [flat_fail_eq hQ0]
  have h1 : 1 / Q ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  nlinarith [sq_nonneg (1 - 1 / Q)]

/-- **Q 不可去的定量形式**：对任何 `C < 2`，存在平坦族成员 `Q = 2^m`（`m ≥ 2`）使
`1 − P*₁ > C·ā`（`ā = 1/2`）。故 Q-无关常数 `C` 必须 ≥ 2。 -/
theorem q_not_removable (C : ℝ) (hC : C < 2) :
    ∃ Q : ℝ, 4 ≤ Q ∧ C * (1 / 2) < 1 - (2 / Q - 1 / Q ^ 2) := by
  have hd : 0 < 1 - C / 2 := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (y := (2 : ℝ)) (2 / (1 - C / 2)) (by norm_num)
  have hQ4 : (4 : ℝ) ≤ 2 ^ (k + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨2 ^ (k + 2), hQ4, ?_⟩
  have hQ0 : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
  rw [flat_fail_eq hQ0]
  have hmono : (2 : ℝ) ^ k ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hbig : 2 / (1 - C / 2) < 2 ^ (k + 2) := lt_of_lt_of_le hk hmono
  have h2d : 0 < 2 / (1 - C / 2) := by positivity
  have hinv : 1 / 2 ^ (k + 2) < 1 / (2 / (1 - C / 2)) := one_div_lt_one_div_of_lt h2d hbig
  have hsimp : 1 / (2 / (1 - C / 2)) = (1 - C / 2) / 2 := by
    field_simp
  rw [hsimp] at hinv
  have hxpos : (0 : ℝ) < 1 / 2 ^ (k + 2) := by positivity
  have hfin : C / 2 < (1 - 1 / 2 ^ (k + 2)) ^ 2 := by
    nlinarith [hinv, hxpos, sq_nonneg (1 / (2 : ℝ) ^ (k + 2))]
  linarith

/-- **平坦族的 N 副本下界（支撑界）**：`p_x^{(N)}` 的支撑 ≤ `2^N` ⟹ `F ≤ 2^N` ⟹
`1 − P*_N ≥ 1 − 2^N/Q`。于是 `Q ≫ 2^N` 时失败率 → 1，而 `ā^N = 2^{−N}`。 -/
theorem flat_support_bound {Q : ℝ} {N : ℕ} (hQ : 2 ^ (N + 1) ≤ Q) :
    (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ N / Q := by
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have hQpos : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQ
  have h2 : (2 : ℝ) ^ N / Q ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hQpos (by norm_num)]
    have hp : (2 : ℝ) ^ (N + 1) = 2 ^ N * 2 := pow_succ _ _
    nlinarith [hQ, hp]
  linarith

/-- **猜测 `(1−ā)ā^{N−1} ≤ 1−P*_N` 的反例核**（Q = 2 平坦族，`ā = 1/2`）：
该族精确地 `1 − P*_N = 2^{−(N+1)}`，而猜测给出 `2^{−N}`。 -/
theorem guess_false (N : ℕ) :
    (1 / 2 : ℝ) ^ (N + 1) < (1 / 2) ^ N := by
  have hpos : (0 : ℝ) < (1 / 2) ^ N := by positivity
  have h : (1 / 2 : ℝ) ^ (N + 1) = (1 / 2) ^ N * (1 / 2) := pow_succ _ _
  rw [h]
  nlinarith

end Flat

end G16BarrierSharp
