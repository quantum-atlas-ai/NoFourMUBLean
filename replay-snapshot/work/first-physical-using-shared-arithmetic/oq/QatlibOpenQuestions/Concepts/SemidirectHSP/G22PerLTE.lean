/-
G22PerLTE.lean —— R24：`per(d,ν)` 的 CRT + LTE 闭式，以及 `u ↦ L(u)` 的归约（零 sorry）

对应 `routes/R24-per-lean.md`（逐条状态）与 `routes/R18-abar-spectrum.md` §2/§3。

本文件机检 R18 里仍是**纸面**的两块：

* §1 `M^(c) = G ν c = Σ_{j<c} ν^j` 的几何级数代数（望远镜、乘法分解、`gcd(G,ν)=1`）；
* §2 `per(d,ν) := min{c ≥ 1 : d ∣ G ν c}` 的定义与**主定理 `per_dvd_iff`**
      `per d ν ∣ c ↔ d ∣ G ν c`（对一切 `d ≥ 1`，**不假设** `gcd(ν,d)=1`：无解时 `per = 0`，
      而 `0 ∣ c ↔ c = 0` 与 `d ∣ G ν c` 恰好同真同假）；
* §3 CRT 面：`per_lcm`：`per (lcm d₁ d₂) ν = lcm (per d₁ ν) (per d₂ ν)`；
* §4 素数幂三支（`f = v_p(ν-1)`）：
      (i) `p^e ∣ ν-1`：`per (p^e) ν = p^e`（**已机检**）
      (ii) `p` 奇、`p ∣ ν-1`、`¬ p ∣ ν`：`per (p^e) ν = p^e`（**已机检**，用 Mathlib 的 LTE
           `padicValNat.pow_sub_pow`）
      (iii) `¬ p ∣ ν-1`：`p^e ∣ G ν c ↔ p^e ∣ ν^c - 1`（**已机检**；把它读成 `ord_{p^e}(ν)` 需要
            单位群的阶，见文档 §3.3，标 [纸面]）
      (iv) `p = 2, ν ≡ 3 (mod 4)`：**纸面**，见文档 §3.4（缺 2-adic 分支引理，本文件给出条件形式）。
* §5 `F_m` 的单调性（R18-A6）与 `u ↦ L(u)` 的归约（R18-C）：`N m L` 关于 `L` 单调不增、
      `L(u) ≥ L_min`、`N m (L u) ≤ N m L_min`、最大值在 `u* = (q₁/p*, 0)` 取到，
      以及 `L_min ≥ 2` 时的普适界 `2 · N m L_min ≤ m² + 1`（R18-D 的计数核）。

记号约定：`ν : ℕ`（**总取 `ν mod q` 的规范代表元**；R18 的 `ν ∈ (ℤ/q)^×` 由这个自然数代表），
`G ν c` 是整数部分和 `M^(c)` 的规范代表。`per` 用 `Classical.choice`（无解时取 `0`），
所以本文件是非计算的，公理只有 `propext / Classical.choice / Quot.sound`。
-/
module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Tactic

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

namespace G22PerLTE

open Finset
open Classical

/-! ## 1. 几何级数 `M^(c) = G ν c = Σ_{j<c} ν^j` -/

/-- `G ν c = 1 + ν + ⋯ + ν^(c-1)`，即 R18 的 `M^(c)`（规范整数代表）。 -/
def G (ν c : ℕ) : ℕ := ∑ j ∈ Finset.range c, ν ^ j

@[simp] lemma G_zero (ν : ℕ) : G ν 0 = 0 := by simp [G]

@[simp] lemma G_one (ν : ℕ) : G ν 1 = 1 := by simp [G]

lemma G_succ (ν c : ℕ) : G ν (c + 1) = G ν c + ν ^ c := by
  simp [G, Finset.sum_range_succ]

/-- **引理 R18-A1'（望远镜，加法形式）**：`G ν (a+k) = G ν a + ν^a · G ν k`。 -/
lemma G_add (ν a k : ℕ) : G ν (a + k) = G ν a + ν ^ a * G ν k := by
  induction k with
  | zero => simp [G]
  | succ k ih =>
      have h1 : a + (k + 1) = a + k + 1 := by omega
      rw [h1, G_succ, ih, G_succ, pow_add]
      ring

/-- `G ν (a·b) = G ν a · G (ν^a) b`：几何和的乘法分解。 -/
lemma G_mul (ν a b : ℕ) : G ν (a * b) = G ν a * G (ν ^ a) b := by
  induction b with
  | zero => simp [G]
  | succ b ih =>
      have h1 : a * (b + 1) = a * b + a := by ring
      rw [h1, G_add, ih, G_succ, pow_mul]
      ring

lemma dvd_G_mul {d ν a : ℕ} (h : d ∣ G ν a) (b : ℕ) : d ∣ G ν (a * b) := by
  rw [G_mul]
  exact dvd_mul_of_dvd_left h _

/-- `G ν c = 1 + ν · G ν (c-1)`（`c > 0`）：所以 `G ν c ≡ 1 (mod ν)`。 -/
lemma G_eq_one_add (ν c : ℕ) (hc : 0 < c) : G ν c = 1 + ν * G ν (c - 1) := by
  have hc' : c = 1 + (c - 1) := by omega
  conv_lhs => rw [hc']
  rw [G_add, G_one]
  ring

/-- **`gcd(G ν c, ν) = 1`**（`c > 0`）。这是 §2 里唯一用到的"可逆性"：
出场的可逆性是 `ν` 对 `G` 的，**不是** `ν - 1` 对 `d` 的。 -/
lemma coprime_G_nu (ν c : ℕ) (hc : 0 < c) : Nat.Coprime (G ν c) ν := by
  have h := G_eq_one_add ν c hc
  rw [h, Nat.coprime_comm]
  exact (Nat.coprime_add_mul_left_right ν 1 (G ν (c - 1))).mpr (by simp)

/-- `d ∣ ν-1` 时 `G ν c ≡ c (mod d)`：逐项 `ν^j ≡ 1`。 -/
lemma G_modEq_of_dvd_sub_one {d ν : ℕ} (hν : 1 ≤ ν) (h : d ∣ ν - 1) :
    ∀ c, G ν c ≡ c [MOD d] := by
  obtain ⟨k, hk⟩ := h
  have hνeq : ν = d * k + 1 := by omega
  have hν1 : ν ≡ 1 [MOD d] := by
    rw [Nat.ModEq, hνeq, Nat.mul_add_mod_self_left]
  intro c
  induction c with
  | zero => exact Nat.ModEq.refl 0
  | succ c ih =>
      rw [G_succ]
      exact ih.add (by simpa using hν1.pow c)

/-- `d ∣ ν-1`（`d ≥ 1`）时 `d ∣ G ν c ↔ d ∣ c`。 -/
lemma dvd_G_iff_dvd {d : ℕ} (_hd : 0 < d) {ν : ℕ} (hν : 1 ≤ ν) (h : d ∣ ν - 1) (c : ℕ) :
    d ∣ G ν c ↔ d ∣ c :=
  (G_modEq_of_dvd_sub_one hν h c).dvd_iff dvd_rfl

/-! ## 2. `per(d,ν)`：定义与主定理

R18-A3 说 `Z_d = {c ≥ 1 : d ∣ M^(c)}` 是 `per(d,ν)` 的倍数集。这里直接**定义**
`per = min Z_d`（`Z_d = ∅` 时取 `0`），然后证明"`Z_d` = `per` 的倍数集"就是主定理。 -/

/-- `per(d,ν) = min{c ≥ 1 : d ∣ G ν c}`；不存在这样的 `c` 时取 `0`。 -/
noncomputable def per (d ν : ℕ) : ℕ :=
  if h : ∃ c, 0 < c ∧ d ∣ G ν c then Nat.find h else 0

variable {d ν c d' : ℕ}

lemma per_pos (h : ∃ c, 0 < c ∧ d ∣ G ν c) : 0 < per d ν := by
  classical
  rw [per, dif_pos h]
  exact (Nat.find_spec h).1

lemma dvd_G_per (h : ∃ c, 0 < c ∧ d ∣ G ν c) : d ∣ G ν (per d ν) := by
  classical
  rw [per, dif_pos h]
  exact (Nat.find_spec h).2

lemma per_le (h : ∃ c, 0 < c ∧ d ∣ G ν c) (hc : 0 < c) (hd : d ∣ G ν c) : per d ν ≤ c := by
  classical
  rw [per, dif_pos h]
  exact Nat.find_min' h ⟨hc, hd⟩

/-- **主定理 `per_dvd_iff`（R18-A3 的核心）**：
`per(d,ν) ∣ c ⟺ d ∣ M^(c)`。对一切 `d ≥ 1` 成立，**不假设** `gcd(ν,d) = 1`。

* 无解时 `per = 0`，两边在 `c = 0` 同真、在 `c > 0` 同假；
* 有解时 `per` 是 `Z_d` 的最小元，`Z_d` 对减法封闭（用 `gcd(ν, G ν per) = 1` 消去 `ν^(per·q)`）。 -/
theorem per_dvd_iff (d ν : ℕ) (_hd : 0 < d) (c : ℕ) : per d ν ∣ c ↔ d ∣ G ν c := by
  classical
  by_cases h : ∃ c, 0 < c ∧ d ∣ G ν c
  · have hpos := per_pos h
    have hdvd := dvd_G_per h
    constructor
    · rintro ⟨k, rfl⟩
      exact dvd_G_mul hdvd k
    · intro hc
      rcases Nat.eq_zero_or_pos c with hc0 | hcpos
      · rw [hc0]
        exact dvd_zero _
      · obtain ⟨q, r, hr, hc'⟩ : ∃ q r, r < per d ν ∧ c = per d ν * q + r :=
          ⟨c / per d ν, c % per d ν, Nat.mod_lt _ hpos, (Nat.div_add_mod c (per d ν)).symm⟩
        have hdc : d ∣ G ν (per d ν * q) + ν ^ (per d ν * q) * G ν r := by
          rw [← G_add, ← hc']
          exact hc
        have h1 : d ∣ G ν (per d ν * q) := dvd_G_mul hdvd q
        have h2 : d ∣ ν ^ (per d ν * q) * G ν r := (Nat.dvd_add_iff_right h1).mpr hdc
        have hcop : Nat.Coprime d ν :=
          Nat.Coprime.coprime_dvd_left hdvd (coprime_G_nu ν (per d ν) hpos)
        have hcop' : Nat.Coprime d (ν ^ (per d ν * q)) := Nat.Coprime.pow_right _ hcop
        have h3 : d ∣ G ν r := (Nat.Coprime.dvd_mul_left hcop').mp h2
        rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · refine ⟨q, ?_⟩
          rw [hc', hr0, Nat.add_zero]
        · exact absurd (per_le h hrpos h3) (by omega)
  · have hper : per d ν = 0 := by rw [per, dif_neg h]
    rw [hper]
    constructor
    · intro hc
      obtain rfl := Nat.eq_zero_of_zero_dvd hc
      exact dvd_zero _
    · intro hdG
      rcases Nat.eq_zero_or_pos c with hc0 | hcpos
      · exact zero_dvd_iff.mpr hc0
      · exact absurd ⟨c, hcpos, hdG⟩ h

/-- `per(0,ν) = 0`：`G ν c ≥ 1 > 0`，故 `0 ∤ G ν c` 对一切 `c > 0`。 -/
lemma per_zero (ν : ℕ) : per 0 ν = 0 := by
  classical
  rw [per, dif_neg]
  rintro ⟨c, hc, hdvd⟩
  have hG : 0 < G ν c := by
    have h := G_eq_one_add ν c hc
    have : 1 ≤ G ν c := by
      rw [h]; exact Nat.le_add_right _ _
    omega
  have := Nat.eq_zero_of_zero_dvd hdvd
  omega

/-- `d ∣ d' ⟹ per(d,ν) ∣ per(d',ν)`（R18-A3(2)：`per` 沿整除格单调）。 -/
lemma per_dvd_per_of_dvd (hd : 0 < d) (h : d ∣ d') : per d ν ∣ per d' ν := by
  rcases Nat.eq_zero_or_pos d' with hd' | hd'
  · rw [hd', per_zero]
    exact dvd_zero _
  · exact (per_dvd_iff d ν hd (per d' ν)).mpr
      (dvd_trans h ((per_dvd_iff d' ν hd' (per d' ν)).mp dvd_rfl))

/-- `per(1,ν) = 1`（`1` 整除一切，最小值是 `1`）。 -/
@[simp] lemma per_one (ν : ℕ) : per 1 ν = 1 :=
  Nat.dvd_antisymm ((per_dvd_iff 1 ν one_pos 1).mpr (one_dvd (G ν 1))) (one_dvd _)

/-- `per(d,ν) = 1 ⟹ d = 1`：因为 `G ν 1 = 1`。 -/
lemma eq_one_of_per_eq_one (hd : 0 < d) (h : per d ν = 1) : d = 1 := by
  have h1 : d ∣ G ν 1 := (per_dvd_iff d ν hd 1).mp (by simp [h])
  simpa using h1

/-- 有解 + `d ≥ 2` ⟹ `per(d,ν) ≥ 2`（R18-A3′ 的"`d ≥ 2 ⟹ κ_d ≥ 2`"）。 -/
lemma two_le_per (h : ∃ c, 0 < c ∧ d ∣ G ν c) (hd : 2 ≤ d) : 2 ≤ per d ν := by
  have hpos := per_pos h
  rcases Nat.lt_or_ge (per d ν) 2 with hlt | hge
  · have h1 : per d ν = 1 := by omega
    have := eq_one_of_per_eq_one (by omega : 0 < d) h1
    omega
  · exact hge

/-- **`gcd(ν,q) = 1` 时 `per(·,ν)` 在 `q` 的因子上处处有解**：取 `c = φ(q)·q`。
（R18 的 `ν_i ∈ (ℤ/q_i)^×` 前提就是这里的 `Nat.Coprime ν q`。） -/
lemma exists_dvd_G_of_coprime {q ν : ℕ} (hq : 0 < q) (hν : 1 ≤ ν) (hcop : Nat.Coprime ν q) :
    ∃ c, 0 < c ∧ q ∣ G ν c := by
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hq.ne') with hq1 | hq2
  · subst hq1
    exact ⟨1, Nat.one_pos, one_dvd _⟩
  · have h1 : 1 ≤ ν ^ q.totient := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    have hmod : q ∣ ν ^ q.totient - 1 :=
      (Nat.modEq_iff_dvd' h1).mp (Nat.ModEq.pow_totient hcop).symm
    refine ⟨q.totient * q, Nat.mul_pos (Nat.totient_pos.mpr hq) hq, ?_⟩
    rw [G_mul]
    exact dvd_mul_of_dvd_right ((dvd_G_iff_dvd hq h1 hmod q).mpr dvd_rfl) _

/-- `q` 的每个正因子 `d` 上 `per d ν > 0`（用 `Nat.Coprime ν q`）。 -/
lemma per_pos_of_dvd {q d ν : ℕ} (hq : 0 < q) (hν : 1 ≤ ν) (hcop : Nat.Coprime ν q)
    (_hd : 0 < d) (hdq : d ∣ q) : 0 < per d ν := by
  obtain ⟨c, hc, hqc⟩ := exists_dvd_G_of_coprime hq hν hcop
  exact per_pos ⟨c, hc, dvd_trans hdq hqc⟩

/-! ## 3. CRT 面：`per` 在 `lcm` 上逐点 -/

/-- **定理 `per_lcm`（CRT）**：`per(lcm(d₁,d₂),ν) = lcm(per(d₁,ν), per(d₂,ν))`。

证明只用 `per_dvd_iff` + `lcm` 的泛性质（`lcm_dvd_iff`），**不需要** `d₁,d₂` 互素，
也不需要 `ν` 可逆：两条 `dvd` 方向都在 `per_dvd_iff` 里自动处理了无解情形。 -/
theorem per_lcm (d₁ d₂ ν : ℕ) (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    per (Nat.lcm d₁ d₂) ν = Nat.lcm (per d₁ ν) (per d₂ ν) := by
  have hl : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos h₁ h₂
  refine Nat.dvd_antisymm ?_ ?_
  · rw [per_dvd_iff _ _ hl, Nat.lcm_dvd_iff]
    exact ⟨(per_dvd_iff d₁ ν h₁ _).mp (Nat.dvd_lcm_left _ _),
      (per_dvd_iff d₂ ν h₂ _).mp (Nat.dvd_lcm_right _ _)⟩
  · rw [Nat.lcm_dvd_iff]
    exact ⟨per_dvd_per_of_dvd h₁ (Nat.dvd_lcm_left d₁ d₂),
      per_dvd_per_of_dvd h₂ (Nat.dvd_lcm_right d₁ d₂)⟩

/-- `per` 关于第二个参数（模数 `d`）也是"乘法"的：`d₁ ∣ d₂ ⟹ per d₁ ∣ per d₂` 已由
`per_dvd_per_of_dvd` 给出；这里是它的 `lcm` 推论：`per (lcm d₁ d₂) = lcm (per d₁) (per d₂)`
对**任意** `ν` 成立（含无解情形，此时两边都是 `0`）。 -/
theorem per_lcm_lcm (d₁ d₂ ν : ℕ) (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    per (d₁.lcm d₂) ν = (per d₁ ν).lcm (per d₂ ν) := per_lcm d₁ d₂ ν h₁ h₂

/-! ## 4. 素数幂：三支

R18-A3(3) 的闭式在 `p^a` 上是三支（这里 `f = v_p(ν-1)`）：

* `f ≥ 1`（即 `p ∣ ν-1`）且 `p` 奇（或 `p = 2` 且 `4 ∣ ν-1`）：`per(p^e) = p^e`；
* `f ≥ e`（更强）：`per(p^e) = p^e`（不需要 `p` 奇）；
* `f = 0`：`p^e ∣ G ν c ↔ p^e ∣ ν^c - 1`（`per` 退化为乘法阶）；
* `p = 2, ν ≡ 3 (4)`：`per(2^e) = 2^max(1, e+1-v₂(ν+1))` —— **[纸面]**，见文档 §3.4。
-/

/-- **分支 (i)**：`p^e ∣ ν - 1` ⟹ `per(p^e,ν) = p^e`（不需要 `p` 奇）。 -/
theorem per_prime_pow_of_dvd_sub_one {p e : ℕ} (hp : p.Prime) (_he : 0 < e) {ν : ℕ}
    (hν : 1 ≤ ν) (h : p ^ e ∣ ν - 1) : per (p ^ e) ν = p ^ e := by
  have hd : 0 < p ^ e := pow_pos hp.pos e
  refine Nat.dvd_antisymm ?_ ?_
  · rw [per_dvd_iff _ _ hd]
    exact (dvd_G_iff_dvd hd hν h (p ^ e)).mpr dvd_rfl
  · exact (dvd_G_iff_dvd hd hν h (per (p ^ e) ν)).mp
      ((per_dvd_iff (p ^ e) ν hd (per (p ^ e) ν)).mp dvd_rfl)
/-- `(ν-1)·G ν c + 1 = ν^c`（`1 ≤ ν`）：Mathlib 的 `geom_sum_mul_add` 的直接推论。 -/
lemma sub_one_mul_G_add_one (hν : 1 ≤ ν) (c : ℕ) : (ν - 1) * G ν c + 1 = ν ^ c := by
  have hsub : (ν - 1) + 1 = ν := Nat.sub_add_cancel hν
  have hG : G ν c = G ((ν - 1) + 1) c := by rw [hsub]
  rw [hG, mul_comm, ← hsub]
  exact geom_sum_mul_add (ν - 1) c

/-- **分支 (ii)（LTE）**：`p` 奇、`p ∣ ν-1`、`¬ p ∣ ν`、`ν > 1` ⟹ `per(p^e,ν) = p^e`

这是 R18-A3(3) 的"`1 ≤ f < e`"行：`v_p(G ν c) = v_p(c)`（LTE：`v_p(ν^c-1) = f + v_p(c)`，
再减去 `f = v_p(ν-1)`），故 `p^e ∣ G ν c ↔ p^e ∣ c`。 -/
theorem per_prime_pow_of_lte {p e : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {ν : ℕ}
    (hν : 1 < ν) (h1 : p ∣ ν - 1) (h2 : ¬ p ∣ ν) (_he : 0 < e) :
    per (p ^ e) ν = p ^ e := by
  have hpodd : Odd p := hp.odd_of_ne_two hodd
  have hd : 0 < p ^ e := pow_pos hp.pos e
  haveI : Fact p.Prime := ⟨hp⟩
  have key : ∀ c, p ^ e ∣ G ν c ↔ p ^ e ∣ c := by
    intro c
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · rw [hc0]; simp
    · have hid : (ν - 1) * G ν c + 1 = ν ^ c := sub_one_mul_G_add_one hν.le c
      have hsub : (ν - 1) * G ν c = ν ^ c - 1 := by omega
      have hG1 : 1 ≤ G ν c := by
        have h := G_eq_one_add ν c hcpos
        have : 1 ≤ 1 + ν * G ν (c - 1) := Nat.le_add_right _ _
        omega
      have hG : G ν c ≠ 0 := by omega
      have hνm1 : ν - 1 ≠ 0 := by omega
      have hlte : padicValNat p (ν ^ c - 1) = padicValNat p (ν - 1) + padicValNat p c := by
        have := padicValNat.pow_sub_pow (y := 1) hpodd hν h1 h2 hcpos.ne'
        simpa using this
      have hmul : padicValNat p ((ν - 1) * G ν c)
          = padicValNat p (ν - 1) + padicValNat p (G ν c) :=
        padicValNat.mul hνm1 hG
      have hv : padicValNat p (G ν c) = padicValNat p c := by
        rw [hsub] at hmul
        omega
      rw [padicValNat_dvd_iff_le hG, padicValNat_dvd_iff_le hcpos.ne', hv]
  refine Nat.dvd_antisymm ?_ ?_
  · rw [per_dvd_iff _ _ hd]
    exact (key (p ^ e)).mpr dvd_rfl
  · exact (key (per (p ^ e) ν)).mp ((per_dvd_iff (p ^ e) ν hd (per (p ^ e) ν)).mp dvd_rfl)

/-- **分支 (iii)**：`¬ p ∣ ν-1` ⟹ `p^e ∣ G ν c ↔ p^e ∣ ν^c - 1`。

即 `per` 在这一支退化为**乘法阶**：`per(p^e,ν) = ord_{p^e}(ν)`（阶的等式需要把
`Nat.find` 与 `orderOf` 在 `(ℤ/p^e)^×` 中的最小性对齐，见文档 §3.3，标 [纸面]）。 -/
theorem per_prime_pow_coprime_iff {p e : ℕ} (hp : p.Prime) (he : 0 < e) {ν : ℕ}
    (hν : 1 ≤ ν) (h : ¬ p ∣ ν - 1) (c : ℕ) :
    p ^ e ∣ G ν c ↔ p ^ e ∣ ν ^ c - 1 := by
  have hid : (ν - 1) * G ν c + 1 = ν ^ c := sub_one_mul_G_add_one hν c
  have hsub : (ν - 1) * G ν c = ν ^ c - 1 := by omega
  have hcop : Nat.Coprime (ν - 1) (p ^ e) := by
    rw [Nat.coprime_pow_right_iff he, Nat.coprime_comm]
    exact (hp.coprime_iff_not_dvd).mpr h
  rw [← hsub]
  exact (Nat.Coprime.dvd_mul_left hcop.symm).symm

/-- `p` 素、`p ∣ ν-1` ⟹ `per(p,ν) = p`（R18-A3′ 的"`ν ≡ 1` 支"）。 -/
theorem per_prime_of_dvd_sub_one {p : ℕ} (hp : p.Prime) {ν : ℕ} (hν : 1 ≤ ν)
    (h : p ∣ ν - 1) : per p ν = p := by
  have := per_prime_pow_of_dvd_sub_one hp (e := 1) one_pos hν (by simpa using h)
  simpa using this

/-! ### 4.4 `p = 2, ν ≡ 3 (mod 4)`（**[纸面]**，条件形式）

R18-A3(3) 的 2-adic 分支：`ν ≡ 3 (4)` 时 `v₂(G ν c) = v₂(ν+1) - 1 + v₂(c)`（`c` 偶），
`per(2^e) = 2^max(1, e+1-v₂(ν+1))`。Mathlib 的 `padicValNat.pow_two_sub_one` 需要 `Even c`，
把它整成 `per` 的闭式还缺一条"`c` 奇 ⟹ `G ν c` 奇"的引理与 `Nat.find` 的最小性对齐。
本文件只给出**条件形式**（把缺的引理写成假设，编译器验证归约本身）。 -/

/-- **分支 (iv) 的条件形式**：如果 `2^e ∣ G ν c ↔ 2^e ∣ c`（这正是 `ν ≡ 1 (4)` 时的 2-adic LTE），
则 `per(2^e,ν) = 2^e`。 -/
theorem per_two_pow_of_key {e : ℕ} (_he : 0 < e) {ν : ℕ}
    (key : ∀ c, 2 ^ e ∣ G ν c ↔ 2 ^ e ∣ c) : per (2 ^ e) ν = 2 ^ e := by
  have hd : 0 < 2 ^ e := pow_pos (by norm_num) e
  refine Nat.dvd_antisymm ?_ ?_
  · rw [per_dvd_iff _ _ hd]
    exact (key (2 ^ e)).mpr dvd_rfl
  · exact (key (per (2 ^ e) ν)).mp ((per_dvd_iff (2 ^ e) ν hd (per (2 ^ e) ν)).mp dvd_rfl)

/-! ## 5. `F_m` 的单调性与 `u ↦ L(u)` 的归约（R18-A6 / R18-C）

R18-B 的闭式：`N(m,L) = #{对 (b,b') : L ∣ b-b'} = r(a+1)² + (L-r)a²`（`m = aL+r`）。
下面用**等价但更好用的形式** `N(m,L) = m·⌊m/L⌋ + (m%L)·(⌊m/L⌋+1)`（两者相等，见
`N_eq_ar`），单调性 `L ↦ N(m,L)` 就变成两步初等算术。 -/

/-- 对计数 `N(m,L) = #{b < m}·(m/L) + #{b < m : b%L < m%L}`（G15 的 `collPairs` 的闭式）。 -/
def N (m L : ℕ) : ℕ := m * (m / L) + (m % L) * (m / L + 1)

/-- `N(m,L)` 的 `(a,r)` 形式：`m = aL+r` ⟹ `N = a²L + 2ar + r`，与 R18-B 的
`r(a+1)² + (L-r)a²` 相同。 -/
lemma N_eq_ar (m L a r : ℕ) (hL : 0 < L) (hr : r < L) (hm : m = a * L + r) :
    N m L = a ^ 2 * L + 2 * a * r + r := by
  have hdiv : m / L = a := by
    rw [hm, Nat.mul_comm a L, Nat.mul_add_div hL, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : m % L = r := by
    rw [hm, Nat.mul_comm a L, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [N, hdiv, hmod, hm]
  ring

/-- `N(m,L) ≥ m·⌊m/L⌋`。 -/
lemma le_N (m L : ℕ) : m * (m / L) ≤ N m L := Nat.le_add_right _ _

/-- **`N` 关于 `L` 单步单调不增**（R18-A6 的计数核）。 -/
lemma N_succ_le (m L : ℕ) (hL : 0 < L) : N m (L + 1) ≤ N m L := by
  set a := m / L with ha
  set r := m % L with hr
  set a' := m / (L + 1) with ha'
  set r' := m % (L + 1) with hr'
  have hm : m = a * L + r := by
    rw [ha, hr, Nat.mul_comm]
    exact (Nat.div_add_mod m L).symm
  have hm' : m = a' * (L + 1) + r' := by
    rw [ha', hr', Nat.mul_comm]
    exact (Nat.div_add_mod m (L + 1)).symm
  have hrL : r < L := by rw [hr]; exact Nat.mod_lt _ hL
  have hr'L : r' ≤ L := by
    have h : r' < L + 1 := by rw [hr']; exact Nat.mod_lt _ (Nat.succ_pos L)
    omega
  have ha'le : a' ≤ a := by
    rw [ha', ha]
    exact Nat.div_le_div_left (Nat.le_succ L) hL
  have hNL : N m L = m * a + r * (a + 1) := by rw [N, ← ha, ← hr]
  have hNL' : N m (L + 1) = m * a' + r' * (a' + 1) := by rw [N, ← ha', ← hr']
  rcases Nat.eq_or_lt_of_le ha'le with heq | hlt
  · -- a' = a：`r = r' + a`，差恰为 `a(a+1)`
    have hm2 : m = a * L + (a + r') := by
      rw [hm', heq]
      ring
    have hrr : r = r' + a := by
      have h1 : a * L + r = m := hm.symm
      have h2 : a * L + (a + r') = m := hm2.symm
      have h3 : r = a + r' := Nat.add_left_cancel (h1.trans h2.symm)
      omega
    have hle : N m (L + 1) + a * (a + 1) = N m L := by
      rw [hNL, hNL', heq, hrr]
      ring
    omega
  · -- a' < a：粗界 `N(m,L+1) ≤ m·a' + L·a ≤ m·a ≤ N(m,L)`
    have ha2 : a' + 1 ≤ a := by omega
    have hmul : r' * (a' + 1) ≤ L * a := Nat.mul_le_mul hr'L ha2
    have h1 : N m (L + 1) ≤ m * a' + L * a := by
      rw [hNL']
      exact Nat.add_le_add_left hmul _
    have h2 : m * a' + L * a ≤ m * a := by
      have h3 : m * a' ≤ m * (a - 1) := Nat.mul_le_mul_left m (by omega)
      have h4 : L * a ≤ m := by rw [hm, Nat.mul_comm L a]; exact Nat.le_add_right _ _
      have h5 : m * a' + m = m * (a' + 1) := by ring
      have h6 : m * (a' + 1) ≤ m * a := Nat.mul_le_mul_left m ha2
      calc m * a' + L * a ≤ m * a' + m := Nat.add_le_add_left h4 _
        _ = m * (a' + 1) := h5
        _ ≤ m * a := h6
    have h6 : m * a ≤ N m L := by rw [hNL]; exact Nat.le_add_right _ _
    exact le_trans h1 (le_trans h2 h6)

/-- **R18-A6**：`F_m`（即 `N m ·`）关于 `L` 单调不增。 -/
theorem N_mono (m L L' : ℕ) (hL : 0 < L) (h : L ≤ L') : N m L' ≤ N m L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : N m (L + (k + 1)) ≤ N m (L + k) := by
        have hpos : 0 < L + k := by omega
        simpa [Nat.add_assoc] using N_succ_le m (L + k) hpos
      exact le_trans hstep (ih (Nat.le_add_right L k))

/-- `ρ_u = F_m(L)` 用有理数写：`F_m(L) = N(m,L)/m²`。 -/
noncomputable def F (m L : ℕ) : ℚ := (N m L : ℚ) / (m : ℚ) ^ 2

/-- `F_m` 单调不增（R18-A6 的有理形式）。 -/
theorem F_mono (m L L' : ℕ) (hL : 0 < L) (h : L ≤ L') : F m L' ≤ F m L := by
  unfold F
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp [hm]
  · have h' : (N m L' : ℚ) ≤ (N m L : ℚ) := by exact_mod_cast N_mono m L L' hL h
    have hm2 : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
    exact div_le_div_of_nonneg_right h' hm2.le

/-- `N(m,2) 的上界`：`2·N(m,2) ≤ m² + 1`（R18-D / R18-C1 的计数核，`m = 2q+s`）。 -/
theorem two_mul_N_two (m : ℕ) : 2 * N m 2 ≤ m ^ 2 + 1 := by
  set q := m / 2
  set s := m % 2
  have hdiv : m / 2 = q := rfl
  have hmod : m % 2 = s := rfl
  have hm : m = q * 2 + s := by
    rw [← hdiv, ← hmod, Nat.mul_comm]
    exact (Nat.div_add_mod m 2).symm
  have hs : s ≤ 1 := by
    have h : s < 2 := by rw [← hmod]; exact Nat.mod_lt _ (by norm_num)
    omega
  have hN : N m 2 = 2 * q ^ 2 + 2 * s * q + s := by
    rw [N, hdiv, hmod, hm]
    ring
  rw [hN, hm]
  have hsq : s * s = s := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h | h
    · simp [h]
    · simp [h]
  nlinarith

/-- **R18-D 的计数核**：`L ≥ 2 ⟹ 2·N(m,L) ≤ m² + 1`（故 `ρ_u ≤ 1/2 + 1/(2m²)`）。 -/
theorem two_mul_N_le (m L : ℕ) (hL : 2 ≤ L) : 2 * N m L ≤ m ^ 2 + 1 :=
  le_trans (Nat.mul_le_mul_left 2 (N_mono m 2 L (by norm_num) hL)) (two_mul_N_two m)

/-- `u ↦ L(u) = lcm(per d₁, per d₂)`，`d_i = q_i / gcd(u_i, q_i)`（R18-B）。 -/
noncomputable def Lfun (q₁ q₂ ν₁ ν₂ u₁ u₂ : ℕ) : ℕ :=
  Nat.lcm (per (q₁ / Nat.gcd u₁ q₁) ν₁) (per (q₂ / Nat.gcd u₂ q₂) ν₂)

/-- **`L(u) ≥ L_min`**（定理 R18-C 的归约步）：只要 `Lmin` 被每个"素因子层"的 `per(p,ν_i)` 下界住，
且某个 `d_i ≥ 2`（`u ≠ 0` 的等价形式），就有 `Lmin ≤ L(u)`。

证明：`d ≥ 2` 有素因子 `p`，`per(p) ∣ per(d)`（`per` 沿整除格单调），故 `Lmin ≤ per(p) ≤ per(d) ≤ lcm`。 -/
theorem L_ge_Lmin {q₁ q₂ ν₁ ν₂ Lmin : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hν₁ : 1 ≤ ν₁) (hν₂ : 1 ≤ ν₂)
    (hc₁ : Nat.Coprime ν₁ q₁) (hc₂ : Nat.Coprime ν₂ q₂) (_hLmin : 0 < Lmin)
    (h₁ : ∀ p, p.Prime → p ∣ q₁ → Lmin ≤ per p ν₁)
    (h₂ : ∀ p, p.Prime → p ∣ q₂ → Lmin ≤ per p ν₂)
    {u₁ u₂ : ℕ} (hne : 2 ≤ q₁ / Nat.gcd u₁ q₁ ∨ 2 ≤ q₂ / Nat.gcd u₂ q₂) :
    Lmin ≤ Lfun q₁ q₂ ν₁ ν₂ u₁ u₂ := by
  unfold Lfun
  have key : ∀ {q ν d : ℕ}, 0 < q → 1 ≤ ν → Nat.Coprime ν q →
      (∀ p, p.Prime → p ∣ q → Lmin ≤ per p ν) → 2 ≤ d → d ∣ q → Lmin ≤ per d ν := by
    intro q ν d hq hν hc hl hd2 hdq
    obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have hperpos : 0 < per d ν := per_pos_of_dvd hq hν hc (by omega) hdq
    have hle : per p ν ≤ per d ν :=
      Nat.le_of_dvd hperpos (per_dvd_per_of_dvd hpp.pos hpd)
    exact le_trans (hl p hpp (dvd_trans hpd hdq)) hle
  rcases hne with hne | hne
  · have hd : Lmin ≤ per (q₁ / Nat.gcd u₁ q₁) ν₁ :=
      key hq₁ hν₁ hc₁ h₁ hne (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right u₁ q₁))
    have hlcm : 0 < Nat.lcm (per (q₁ / Nat.gcd u₁ q₁) ν₁) (per (q₂ / Nat.gcd u₂ q₂) ν₂) :=
      Nat.lcm_pos
        (per_pos_of_dvd hq₁ hν₁ hc₁ (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) hq₁) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))
        (per_pos_of_dvd hq₂ hν₂ hc₂ (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) hq₂) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))
    exact le_trans hd (Nat.le_of_dvd hlcm (Nat.dvd_lcm_left _ _))
  · have hd : Lmin ≤ per (q₂ / Nat.gcd u₂ q₂) ν₂ :=
      key hq₂ hν₂ hc₂ h₂ hne (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right u₂ q₂))
    have hlcm : 0 < Nat.lcm (per (q₁ / Nat.gcd u₁ q₁) ν₁) (per (q₂ / Nat.gcd u₂ q₂) ν₂) :=
      Nat.lcm_pos
        (per_pos_of_dvd hq₁ hν₁ hc₁ (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) hq₁) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))
        (per_pos_of_dvd hq₂ hν₂ hc₂ (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) hq₂) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))
    exact le_trans hd (Nat.le_of_dvd hlcm (Nat.dvd_lcm_right _ _))

/-- **定理 R18-C（`ā` 的上界方向）**：`N m (L(u)) ≤ N m L_min`。 -/
theorem L_min_le {q₁ q₂ ν₁ ν₂ m Lmin : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hν₁ : 1 ≤ ν₁) (hν₂ : 1 ≤ ν₂)
    (hc₁ : Nat.Coprime ν₁ q₁) (hc₂ : Nat.Coprime ν₂ q₂) (hLmin : 0 < Lmin)
    (h₁ : ∀ p, p.Prime → p ∣ q₁ → Lmin ≤ per p ν₁)
    (h₂ : ∀ p, p.Prime → p ∣ q₂ → Lmin ≤ per p ν₂)
    {u₁ u₂ : ℕ} (hne : 2 ≤ q₁ / Nat.gcd u₁ q₁ ∨ 2 ≤ q₂ / Nat.gcd u₂ q₂) :
    N m (Lfun q₁ q₂ ν₁ ν₂ u₁ u₂) ≤ N m Lmin :=
  N_mono m Lmin _ hLmin (L_ge_Lmin hq₁ hq₂ hν₁ hν₂ hc₁ hc₂ hLmin h₁ h₂ hne)

/-- **定理 R18-C（取到方向）**：`u* = (q₁/p, 0)`（`p ∣ q₁`）给出 `L(u*) = per(p,ν₁)`。 -/
theorem Lfun_at {q₁ q₂ ν₁ ν₂ : ℕ} {p : ℕ} (hp : p.Prime) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hpq : p ∣ q₁) : Lfun q₁ q₂ ν₁ ν₂ (q₁ / p) 0 = per p ν₁ := by
  unfold Lfun
  obtain ⟨k, hk⟩ := hpq
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.mul_zero] at hk; omega
    · exact h
  have hq : q₁ / p = k := by rw [hk, Nat.mul_div_right _ hp.pos]
  have hd₁ : q₁ / Nat.gcd (q₁ / p) q₁ = p := by
    have hkdvd : k ∣ q₁ := ⟨p, by rw [hk, Nat.mul_comm]⟩
    rw [hq, Nat.gcd_eq_left hkdvd, hk, Nat.mul_div_left p hkpos]
  have hd₂ : q₂ / Nat.gcd 0 q₂ = 1 := by
    rw [Nat.gcd_zero_left, Nat.div_self hq₂]
  rw [hd₁, hd₂, per_one]
  simp

/-- **定理 R18-C（完整形式）**：`L_min` 的取值与上界，以及最大值在 `u*` 处**取到**。

* 上界：一切 `u ≠ 0`（即某个 `d_i ≥ 2`）都有 `N m (L(u)) ≤ N m L_min`；
* 取到：若 `p*` 是达到 `Lmin` 的素因子，则 `u* = (q₁/p*, 0)` 使 `L(u*) = Lmin`。 -/
theorem L_min_eq {q₁ q₂ ν₁ ν₂ m Lmin : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hν₁ : 1 ≤ ν₁) (hν₂ : 1 ≤ ν₂)
    (hc₁ : Nat.Coprime ν₁ q₁) (hc₂ : Nat.Coprime ν₂ q₂) (hLmin : 0 < Lmin)
    (h₁ : ∀ p, p.Prime → p ∣ q₁ → Lmin ≤ per p ν₁)
    (h₂ : ∀ p, p.Prime → p ∣ q₂ → Lmin ≤ per p ν₂)
    (hmin : ∃ p, p.Prime ∧ p ∣ q₁ ∧ per p ν₁ = Lmin) :
    (∀ u₁ u₂, 2 ≤ q₁ / Nat.gcd u₁ q₁ ∨ 2 ≤ q₂ / Nat.gcd u₂ q₂ →
        N m (Lfun q₁ q₂ ν₁ ν₂ u₁ u₂) ≤ N m Lmin)
    ∧ (∃ u₁ u₂, N m (Lfun q₁ q₂ ν₁ ν₂ u₁ u₂) = N m Lmin) := by
  refine ⟨fun u₁ u₂ hne => L_min_le hq₁ hq₂ hν₁ hν₂ hc₁ hc₂ hLmin h₁ h₂ hne, ?_⟩
  obtain ⟨p, hpp, hpq, hpeq⟩ := hmin
  exact ⟨q₁ / p, 0, by rw [Lfun_at hpp hq₁ hq₂ hpq, hpeq]⟩

end G22PerLTE
