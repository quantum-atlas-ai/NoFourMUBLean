/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# G8 · 逐门误差传播的算术内核（零 sorry）

对应 `routes/R12-error-propagation.md`。**本文件只做算术/序论部分**，
即 R12 定理 R12-1（加性望远镜界）、定理 R12-2（乘性轨迹界）、
以及阈值代数中**不需要量子信道理论**的那些步骤。

**明确不做的部分**（见 R12 §5 的诚实边界）：
- 钻石范数、保迹/完全正映射、迹距离 ↔ POVM 区分优势——Mathlib **没有**这些概念
  （`grep -ri "CPTP\|diamond norm\|traceNorm" Mathlib` 无命中；`diamond` 的命中都是序论 ◇）。
  故 R12-1 的**信道级**证明是纸面的；本文件只机检其"概率层面的骨架"：
  若每步的 |P_k − P_{k−1}| ≤ ε_k，则 |P_G − P_0| ≤ Σ ε_k。
- 轨迹展开（Kraus 分解 / 凸混合）的存在性：纸面。

机检内容（全部零 sorry）：
1. `hybrid_telescope` / `hybrid_telescope_const` —— 望远镜界的**纯序论**核心（三角不等式 + 求和）。
2. `succ_lower_of_telescope` —— 由 |Δ| ≤ δ 得 P_G ≥ P_0 − δ。
3. `prod_one_sub_ge_one_sub_sum` —— 联合界：∏(1−ε_i) ≥ 1 − Σε_i（"全部通过"的下界）。
4. `bernoulli_pow` —— (1−ε)^G ≥ 1 − Gε（Bernoulli）。
5. `prod_three_one_sub_ge` —— (1−a)(1−b)(1−c) ≥ 1−(a+b+c)。
6. `mul_one_sub_ge_sub` —— q(1−D) ≥ q − D（0 ≤ q ≤ 1）：乘性界 ⟹ 加性界。
7. `pow_ge_half_iff` —— **精确阈值**：(1−ε)^G ≥ 1/2 ⟺ G·(−log(1−ε)) ≤ log 2。
8. `neg_log_one_sub_ge` —— ε ≤ −log(1−ε)：把 ε_g ≤ c/G 转成乘积条件的那一步（c = log 2 来源）。
9. `threshold_constant` —— 数值核：ε_p, ε_m ≤ 1/10 且 s ≥ 343/500 ⟹ (1−ε_p)(1−ε_m)²·s ≥ 1/2。
10. `poly_preserved` —— 产品 ≥ 1/2 ⟹ P_succ ≥ q₀/2（重复数只翻倍）。
11. `reps_double` —— R' = ln(k/ε)/P ≤ 2R。
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Finset

noncomputable section

namespace G8

/-! ## 1. 望远镜界（hybrid / telescoping）

对应 R12-1 的证明骨架：把"逐门误差"沿电路相加。
真正的信道级论证（每步 |ΔP_k| ≤ ε_g 来自钻石范数与 ½‖·‖₁）是纸面；
这里机检的是**给定每步界之后**的求和与三角不等式。 -/

/-- **非均匀望远镜界**：若第 k 步的成功概率变化 ≤ ε_k，则总变化 ≤ Σ ε_k。 -/
theorem hybrid_telescope (P : ℕ → ℝ) (ε : ℕ → ℝ) (G : ℕ)
    (h : ∀ k, k < G → |P (k + 1) - P k| ≤ ε k) :
    |P G - P 0| ≤ ∑ k ∈ range G, ε k := by
  have htel : P G - P 0 = ∑ k ∈ range G, (P (k + 1) - P k) := by
    rw [Finset.sum_range_sub (fun k => P k) G]
  rw [htel]
  calc |∑ k ∈ range G, (P (k + 1) - P k)| ≤ ∑ k ∈ range G, |P (k + 1) - P k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range G, ε k := by
        exact Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))

/-- **均匀望远镜界**：每步 ≤ ε ⟹ 总变化 ≤ G·ε。 -/
theorem hybrid_telescope_const (P : ℕ → ℝ) (G : ℕ) (ε : ℝ)
    (h : ∀ k, k < G → |P (k + 1) - P k| ≤ ε) :
    |P G - P 0| ≤ G * ε := by
  calc |P G - P 0| ≤ ∑ _k ∈ range G, ε := hybrid_telescope P (fun _ => ε) G h
    _ = G * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- 由 |P_G − P_0| ≤ δ 得单侧下界 `P_G ≥ P_0 − δ`。 -/
theorem succ_lower_of_telescope (P : ℕ → ℝ) (G : ℕ) (δ : ℝ)
    (h : |P G - P 0| ≤ δ) : P 0 - δ ≤ P G := by
  have := (abs_le.mp h).1
  linarith

/-! ## 2. 联合界与 Bernoulli -/

/-- **联合界（乘积形式）**：若第 i 个"故障"概率 ≤ ε_i，则"全部不故障"概率 ≥ 1 − Σε_i。
即 ∏(1−ε_i) ≥ 1 − Σε_i。R12-2 的"轨迹全对"分支概率就是左边。 -/
theorem prod_one_sub_ge_one_sub_sum (G : ℕ) (ε : ℕ → ℝ)
    (h0 : ∀ i, 0 ≤ ε i) (h1 : ∀ i, ε i ≤ 1) :
    1 - ∑ i ∈ range G, ε i ≤ ∏ i ∈ range G, (1 - ε i) := by
  induction G with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hsum : 0 ≤ ∑ i ∈ range n, ε i :=
      Finset.sum_nonneg (fun i _ => h0 i)
    have hlast : 0 ≤ ε n := h0 n
    have hR : 0 ≤ ∏ i ∈ range n, (1 - ε i) :=
      Finset.prod_nonneg (fun i _ => by linarith [h1 i])
    by_cases hcase : 1 ≤ ∑ i ∈ range n, ε i
    · have h1n : 0 ≤ 1 - ε n := by linarith [h1 n]
      have hpos : 0 ≤ (∏ i ∈ range n, (1 - ε i)) * (1 - ε n) := mul_nonneg hR h1n
      linarith
    · have h1n : 0 ≤ 1 - ε n := by linarith [h1 n]
      have step1 : (1 - ∑ i ∈ range n, ε i) * (1 - ε n)
          ≤ (∏ i ∈ range n, (1 - ε i)) * (1 - ε n) :=
        mul_le_mul_of_nonneg_right ih h1n
      have step2 : 1 - (∑ i ∈ range n, ε i + ε n)
          ≤ (1 - ∑ i ∈ range n, ε i) * (1 - ε n) := by
        nlinarith [mul_nonneg hsum hlast]
      linarith

/-- **Bernoulli 不等式**：`(1−ε)^G ≥ 1 − Gε`（0 ≤ ε ≤ 1）。
用于把乘积形式的阈值转成"ε ≤ c/G"的线性条件。比 `prod_one_sub_ge_one_sub_sum`
弱一点（少了 ε² 项），故常数会从 0.377 退化到 0.314（见 R12 §4.3）。 -/
@[nolint unusedArguments] -- Keep the named `h0` hypothesis in the published interface.
theorem bernoulli_pow (G : ℕ) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    1 - G * ε ≤ (1 - ε)^G := by
  induction G with
  | zero => simp
  | succ n ih =>
    have hn : (0:ℝ) ≤ 1 - ε := by linarith
    have key : (1 - n * ε) * (1 - ε) ≤ (1 - ε)^n * (1 - ε) :=
      mul_le_mul_of_nonneg_right ih hn
    have hexp : (1 - n * ε) * (1 - ε) = 1 - ((n:ℝ) + 1) * ε + n * ε^2 := by ring
    have hsq : 0 ≤ (n:ℝ) * ε^2 := by positivity
    have hpow : (1 - ε)^(n + 1) = (1 - ε)^n * (1 - ε) := by ring
    push_cast
    nlinarith [key, hexp, hsq, hpow]

/-- 三个形如 (1−·) 的因子之积 ≥ 1 − 三者之和（0 ≤ a,b,c ≤ 1）。 -/
@[nolint unusedArguments] -- Keep the original named domain hypotheses.
theorem prod_three_one_sub_ge (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) :
    1 - (a + b + c) ≤ (1 - a) * (1 - b) * (1 - c) := by
  have h1 : 0 ≤ 1 - c := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) h1, mul_nonneg ha hc, mul_nonneg hb hc,
    mul_nonneg (mul_nonneg ha hb) hc]

/-- **乘性 ⟹ 加性**：0 ≤ q ≤ 1 时 `q − D ≤ q(1−D)`。
说明 R12-2（乘性，q₀ 倍更好）蕴含 R12-1（加性）。 -/
@[nolint unusedArguments] -- Keep the named `hq0` hypothesis in the published interface.
theorem mul_one_sub_ge_sub (q D : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hD : 0 ≤ D) :
    q - D ≤ q * (1 - D) := by
  nlinarith [mul_nonneg hq0 hD]

/-! ## 3. 阈值代数 -/

/-- **精确阈值（对数形式）**：`(1−ε)^G ≥ 1/2 ⟺ G·(−log(1−ε)) ≤ log 2`。
这是 R12 §4 阈值表的**精确**形式；数值常数由它代入 ε_p, ε_m 得到。 -/
@[nolint unusedArguments] -- Keep the original named domain hypotheses.
theorem pow_ge_half_iff (G : ℕ) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε < 1) :
    (1 - ε)^G ≥ 1/2 ↔ (G:ℝ) * (-Real.log (1 - ε)) ≤ Real.log 2 := by
  have hpos : 0 < 1 - ε := by linarith
  nth_rewrite 1 [← Real.exp_log hpos]
  rw [← Real.exp_nat_mul]
  have hhalf : Real.exp (Real.log (2⁻¹)) = 1/2 := by
    rw [Real.exp_log (by norm_num)]
    norm_num
  rw [← hhalf, ge_iff_le, Real.exp_le_exp]
  have hlog : Real.log (2⁻¹) = -Real.log 2 := Real.log_inv 2
  rw [hlog]
  constructor <;> intro h <;> nlinarith

/-- `ε ≤ −log(1−ε)`：把"ε ≤ c/G"翻译成"G(−log(1−ε)) ≤ c"的那一步
（前者蕴含后者；c = log 2 + log(1−ε_p) + 2log(1−ε_m) 的常数由此而来）。 -/
@[nolint unusedArguments] -- Keep the original named domain hypotheses.
theorem neg_log_one_sub_ge (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε < 1) :
    ε ≤ -Real.log (1 - ε) := by
  have hpos : 0 < 1 - ε := by linarith
  have hexp : 1 - ε ≤ Real.exp (-ε) := by
    have := Real.add_one_le_exp (-ε)
    linarith
  have := (Real.log_le_iff_le_exp hpos).mpr hexp
  linarith

/-- **数值核**：ε_p, ε_m ≤ 1/10 且"剩余因子" s ≥ 343/500 ⟹ 总因子 ≥ 1/2。
`343/500 = 0.686` 是 `1/(2·(9/10)·(81/100)) = 1/0.729` 的上取整；
`9/10 · 81/100 · 343/500 = 250047/500000 = 0.500094 ≥ 1/2`。 -/
@[nolint unusedArguments] -- Keep the original named domain hypotheses.
theorem threshold_constant (ep em s : ℝ) (hep0 : 0 ≤ ep) (hem0 : 0 ≤ em)
    (hep : ep ≤ 1/10) (hem : em ≤ 1/10) (hs0 : 0 ≤ s) (hs : 343/500 ≤ s) :
    1/2 ≤ (1 - ep) * (1 - em)^2 * s := by
  have h1 : (9:ℝ)/10 ≤ 1 - ep := by linarith
  have h1n : (0:ℝ) ≤ 1 - em := by linarith
  have h2' : (9:ℝ)/10 ≤ 1 - em := by linarith
  have hmm : (0:ℝ) ≤ 9/10 := by norm_num
  have h3 : (81:ℝ)/100 ≤ (1 - em)^2 := by
    have := mul_le_mul h2' h2' hmm h1n
    nlinarith [this]
  have h4 : (0:ℝ) ≤ 81/100 := by norm_num
  have h5 : ((9:ℝ)/10) * (81/100) ≤ (1-ep) * (1-em)^2 :=
    mul_le_mul h1 h3 h4 (by linarith)
  have h6 : (0:ℝ) ≤ (1-ep) * (1-em)^2 := by positivity
  have h7 : ((9:ℝ)/10) * (81/100) * (343/500) ≤ (1-ep) * (1-em)^2 * s :=
    mul_le_mul h5 hs (by norm_num) h6
  norm_num at h7 ⊢
  linarith

/-- **poly 保持**：若 P_succ ≥ q₀·(总因子) 且总因子 ≥ 1/2，则 P_succ ≥ q₀/2。 -/
theorem poly_preserved (q0 P prod : ℝ) (hq0 : 0 ≤ q0)
    (hP : q0 * prod ≤ P) (hprod : 1/2 ≤ prod) : q0 / 2 ≤ P := by
  have h : q0 * (1/2) ≤ q0 * prod := mul_le_mul_of_nonneg_left hprod hq0
  linarith

/-- **重复数只翻倍**：P ≥ q₀/2 ⟹ R' = L/P ≤ 2(L/q₀) = 2R（q₀ > 0）。 -/
theorem reps_double (L q0 P : ℝ) (hL : 0 ≤ L) (hq0 : 0 < q0) (hP : q0/2 ≤ P) :
    L / P ≤ 2 * (L / q0) := by
  have hPpos : 0 < P := by linarith
  have h1 : L / P ≤ L / (q0 / 2) := by
    exact div_le_div_of_nonneg_left hL (by linarith) hP
  have h2 : L / (q0 / 2) = 2 * (L / q0) := by
    field_simp
  linarith

end G8
