/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).
# G2-C12 · 引理 C1/C2 + FiberBound：从 ν_{t,i} ≠ 1 消除 Prop 41′ 的显式假设

对应任务：`routes/R2-pgm-extension.md` §7 引理 C1（逐分量块内单射）、
C2（联合块内单射，只需一个非平凡分量）、C3 的纤维计数部分，
以及论文 Prop 41 证明（semidirect_paper.txt L2596–2605 / L2606–2731 两分量版）的
「ν_{t,i} 阶为 p 的非平凡幂 ⟹ 块内单射 ⟹ η_w ≤ L_t = m_t/p」论证链。

本文件承接 `Prop41Lean.lean`（其中 C3 抽象化 `sqrtSum_sq_ge_mul`、Q× 计数、
求和论证 `psuccFormula_ge_of_fiberBound`、包装 `prop41_modulo_C1C2` 已证，
唯 `FiberBound` 是显式假设）。本文件补上最后一块：

**块结构设定**：m = m_t（b-寄存器维数），p 素数，L = m/p（块数），
块 B_j = {p·j, …, p·j+p−1}。ν ∈ ZMod q 是 unit，块内计数序列为几何和
`geoSum ν b = 1 + ν + … + ν^{b−1}`（R1 记号表 M^{(b,i)} = ∑_{j<b} ν_{t,i}^j，
L2415–2431），且 ν 的阶是 p 的幂（∃a, ν^{p^a} = 1；论文实例 ν_t = µ^{p^t}、
µ^{p^k} = 1 时自动成立）。

## 分级总览（全部无 sorry）

**A 级（完整已证）：**
1. **代数层**：`geoSum`（几何和）、加法公式 `geoSum_add`、关键恒等式
   `geoSum_mul_sub_one`：(ν−1)·M^{(s)} = ν^s − 1（L2656–2663 逐分量）。
2. **引理 C1（逐分量块内单射）**：`geoSum_block_inj`：若 geoSum ν (p·j+r) =
   geoSum ν (p·j+r')（0 < r' < r < p），则移位恒等式 + ν unit 给
   M^{(r−r')} = 0，恒等式给 ν^{r−r'} = 1，阶为 p 的非平凡幂（`prime_dvd_of_pow_eq_one`）
   给 p ∣ r−r'，矛盾。Fin m 形式：`geoSum_fin_block_inj`。
3. **引理 C2（联合块内单射）**：fiber 层不直接引用块内单射，而是取一个
   非平凡分量的投影：x_{i*} 是 unit ⟹ 乘 x_{i*} 可消去 ⟹ 同块 b ≠ b' 时
   第一（或第二）分量 M 值必不同 ⟹ wOf 联合值必不同。另一分量无需任何条件
   （即使 ν = 1 且 q_i < p 塌缩也不影响，R2 笔记 §7 C2 注记）。
4. **FiberBound 引理**：`eta_le_of_comp1_blockInj` / `eta_le_of_comp2_blockInj`：
   纤维 η_w^{x} = |S_w^{x}| 中每个块至多贡献 1 个 b，L 个块 ⟹ η_w ≤ L
   （把 S_w^{x} 经块指标 b ↦ b.val/p 单射映入 Fin L 计数）。
   联合版 `fiberBound_of_nontrivial_component`：x ∈ Q× 双分量 unit +
   存在非平凡分量 ⟹ ∀w, η_w^x ≤ L。
5. **Prop 41′ 无假设版本**：`prop41_statement_of_nontrivial_component`：
   接入 Prop41Lean 的 `psuccFormula_ge_of_fiberBound`（其内部 C3 已证），
   前提从显式 FiberBound 替换为「ν₁、ν₂ 均为 unit、阶为 p 的幂、至少一个 ≠ 1、
   p 素数、p ∣ m」。配套：`prop41_statement_pow_instance`（m = p^a、L = p^{a−1}
   的论文实例形状，ν 的 p-幂次前提直接取指数 p^a = m_t）、
   `prop41_statement_concrete`（M1/M2 就是几何和序列 `blockSeq ν` 本身）。

诚实标注：pow 前提「∃a, ν^{p^a} = 1」在论文实例（ν_t = µ^{p^t}、µ^{p^k} = 1）
中自动成立，但本文件不引入 µ 层（那是实例侧 M^{(b,i)} 具体构造的形式化，另一缺口）；
本文件在「给定 ν 层数据」的抽象层面完整关闭 C1/C2 缺口。
-/
module

public import QatlibOpenQuestions.Concepts.SemidirectHSP.Prop41Lean

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false

open Finset G1T40 Prop41Lean

noncomputable section

namespace G2C12

/-! ## 1. 几何和：块内计数序列的具体实例 M^{(b)} = ∑_{j<b} ν^j -/

/-- 几何和 `geoSum ν b = 1 + ν + … + ν^{b−1}`（R1 记号表 L2415–2431 的
`M_t^{(b,i)} = ∑_{j=0}^{b−1} ν_{t,i}^j`）。 -/
def geoSum {q : ℕ} (ν : ZMod q) : ℕ → ZMod q
  | 0 => 0
  | s + 1 => geoSum ν s + ν ^ s

lemma geoSum_zero {q : ℕ} (ν : ZMod q) : geoSum ν 0 = 0 := rfl

lemma geoSum_succ {q : ℕ} (ν : ZMod q) (s : ℕ) :
    geoSum ν (s + 1) = geoSum ν s + ν ^ s := rfl

/-- 加法公式 `M^{(a+b)} = M^{(a)} + ν^a·M^{(b)}`（R2 笔记 §1 恒等式表）。 -/
lemma geoSum_add {q : ℕ} (ν : ZMod q) (a : ℕ) : ∀ b : ℕ,
    geoSum ν (a + b) = geoSum ν a + ν ^ a * geoSum ν b := by
  intro b
  induction b with
  | zero => rw [geoSum_zero, mul_zero, Nat.add_zero, add_zero]
  | succ b ih =>
    have h1 : geoSum ν (a + (b + 1)) = geoSum ν (a + b) + ν ^ (a + b) := geoSum_succ ν _
    rw [h1, ih, geoSum_succ]
    ring

/-- **关键恒等式** `(ν−1)·M^{(s)} = ν^s − 1`（L2656–2663 的逐分量版）。 -/
lemma geoSum_mul_sub_one {q : ℕ} (ν : ZMod q) : ∀ s : ℕ,
    (ν - 1) * geoSum ν s = ν ^ s - 1 := by
  intro s
  induction s with
  | zero => rw [geoSum_zero, mul_zero, pow_zero, sub_self]
  | succ s ih => rw [geoSum_succ, mul_add, ih]; ring

/-- **C1 关键代数步**：`M^{(s)} = 0 ⟹ ν^s = 1`（恒等式直接给出，无需 unit）。 -/
lemma pow_eq_one_of_geoSum_eq_zero {q : ℕ} {ν : ZMod q} {s : ℕ} (h : geoSum ν s = 0) :
    ν ^ s = 1 := by
  have h1 := geoSum_mul_sub_one ν s
  rw [h, mul_zero] at h1
  exact sub_eq_zero.mp h1.symm

/-- **阶为 p 的非平凡幂**：ν ≠ 1 且某 p-幂次为 1，则 ν^s = 1 蕴含 p ∣ s。
证明：ord(ν) ∣ p^a ⟹ ord(ν) = p^b（素数幂的因子是素数幂）；ν ≠ 1 ⟹ b ≥ 1
⟹ p ∣ ord(ν) ∣ s。 -/
lemma prime_dvd_of_pow_eq_one {q : ℕ} {ν : ZMod q} (hne : ν ≠ 1) {p : ℕ}
    (hp : Nat.Prime p) {a s : ℕ} (hpa : ν ^ (p ^ a) = 1) (hs : ν ^ s = 1) :
    p ∣ s := by
  have h1 : orderOf ν ∣ p ^ a := orderOf_dvd_iff_pow_eq_one.mpr hpa
  obtain ⟨b, _hble, hbeq⟩ := (Nat.dvd_prime_pow hp).mp h1
  have hne1 : orderOf ν ≠ 1 := by
    intro hc
    exact hne (orderOf_eq_one_iff.mp hc)
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, Nat.pow_zero] at hbeq
    exact hne1 hbeq
  have hdvd : p ∣ orderOf ν := by
    rw [hbeq]
    exact dvd_pow_self p hb0
  exact Nat.dvd_trans hdvd (orderOf_dvd_iff_pow_eq_one.mpr hs)

/-! ## 2. 引理 C1：逐分量块内单射 -/

/-- **引理 C1**：ν 是 unit、ν ≠ 1、阶为 p 的非平凡幂，则 geoSum ν 在
块 B_j = {p·j, …, p·j+p−1} 内单射。
证明（L2614–2668 逐字）：若 geoSum ν (p·j+r) = geoSum ν (p·j+r')（r' < r < p），
加法公式给 ν^{p·j+r'}·M^{(r−r')} = 0；ν unit 消去得 M^{(r−r')} = 0；
关键恒等式给 ν^{r−r'} = 1；阶为 p 的幂给 p ∣ r−r'，与 0 < r−r' < p 矛盾。 -/
lemma geoSum_block_inj {q : ℕ} {ν : ZMod q} (hunit : IsUnit ν) (hne : ν ≠ 1)
    {p : ℕ} (hp : Nat.Prime p) (hpow : ∃ a : ℕ, ν ^ (p ^ a) = 1)
    (j : ℕ) {r r' : ℕ} (hr'r : r' < r) (hr : r < p) :
    geoSum ν (p * j + r) ≠ geoSum ν (p * j + r') := by
  obtain ⟨a, hpa⟩ := hpow
  intro heq
  have hshift : geoSum ν ((p * j + r') + (r - r'))
      = geoSum ν (p * j + r') + ν ^ (p * j + r') * geoSum ν (r - r') :=
    geoSum_add ν (p * j + r') (r - r')
  have hsame : p * j + r' + (r - r') = p * j + r := by omega
  rw [hsame] at hshift
  rw [hshift] at heq
  have h2 : geoSum ν (p * j + r') + ν ^ (p * j + r') * geoSum ν (r - r')
      = geoSum ν (p * j + r') + 0 := by rw [add_zero]; exact heq
  have hC : ν ^ (p * j + r') * geoSum ν (r - r') = 0 :=
    add_left_cancel h2
  have h0 : geoSum ν (r - r') = 0 :=
    IsUnit.mul_right_cancel (a := geoSum ν (r - r')) (b := ν ^ (p * j + r'))
      (c := 0) (IsUnit.pow _ hunit)
      (by rw [mul_comm, zero_mul]; exact hC)
  have hp1 := pow_eq_one_of_geoSum_eq_zero h0
  have hdvd := prime_dvd_of_pow_eq_one hne hp hpa hp1
  have hpos : 0 < r - r' := by omega
  have hle : p ≤ r - r' := Nat.le_of_dvd hpos hdvd
  omega

/-- 引理 C1 的辅助形式（不对称版，供对称包装）。 -/
private lemma geoSum_fin_block_inj_aux {q m : ℕ} [_nonzero : NeZero q] {p : ℕ} (hp : Nat.Prime p)
    {ν : ZMod q} (hunit : IsUnit ν) (hne : ν ≠ 1) (hpow : ∃ a : ℕ, ν ^ (p ^ a) = 1)
    {b b' : Fin m} (hlt : b'.val < b.val) (hblk : b.val / p = b'.val / p) :
    geoSum ν b.val ≠ geoSum ν b'.val := by
  obtain ⟨a, hpa⟩ := hpow
  set j := b.val / p with hj
  have hb : b.val = p * j + b.val % p := by
    rw [hj]; exact (Nat.div_add_mod b.val p).symm
  have hb' : b'.val = p * j + b'.val % p := by
    have h0 := Nat.div_add_mod b'.val p
    rw [← hblk] at h0
    exact h0.symm
  have hr : b.val % p < p := Nat.mod_lt b.val hp.pos
  have hr' : b'.val % p < p := Nat.mod_lt b'.val hp.pos
  have hlt2 : b'.val % p < b.val % p := by omega
  have key := geoSum_block_inj hunit hne hp ⟨a, hpa⟩ j
    (r := b.val % p) (r' := b'.val % p) hlt2 hr
  rw [← hb, ← hb'] at key
  exact key

/-- **引理 C1 的 Fin m 形式**：同一块内（b.val/p = b'.val/p）不同 b 的
geoSum ν 值必不同。 -/
lemma geoSum_fin_block_inj {q m : ℕ} [NeZero q] {p : ℕ} (hp : Nat.Prime p)
    {ν : ZMod q} (hunit : IsUnit ν) (hne : ν ≠ 1) (hpow : ∃ a : ℕ, ν ^ (p ^ a) = 1)
    {b b' : Fin m} (hneb : b ≠ b') (hblk : b.val / p = b'.val / p) :
    geoSum ν b.val ≠ geoSum ν b'.val := by
  rcases lt_or_gt_of_ne (fun hc => hneb (Fin.val_inj.mp hc)) with h | h
  · exact Ne.symm (geoSum_fin_block_inj_aux hp hunit hne hpow h hblk.symm)
  · exact geoSum_fin_block_inj_aux hp hunit hne hpow h hblk

/-! ## 3. FiberBound 引理：块内单射 ⟹ η_w ≤ L = m/p -/

/-- **FiberBound 计数引理（第一分量承担单射）**：若同块不同 b 的 M1 值必不同
（引理 C1 在联合层的投影形式），且 x.1 可消去（x_{i*} 是 unit），则每个纤维
η_w^{x} ≤ L。证明：S_w^{x} 经块指标 b ↦ ⟨b.val/p⟩ 单射映入 Fin L
（每块至多 1 个原像），故 |S_w^{x}| ≤ L。 -/
lemma eta_le_of_comp1_blockInj {q1 q2 m L p : ℕ} [_nonzeroQ1 : NeZero q1] [_nonzeroQ2 : NeZero q2]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (x : ZMod q1 × ZMod q2)
    (hLp : L * p = m)
    (hcancel : ∀ u v : ZMod q1, x.1 * u = x.1 * v → u = v)
    (hinj : ∀ b b' : Fin m, b ≠ b' → b.val / p = b'.val / p → M1 b ≠ M1 b')
    (w : ZMod q1 × ZMod q2) :
    eta M1 M2 x w ≤ L := by
  have hblock : ∀ b : Fin m, b.val / p < L := fun b =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p L, hLp]; exact b.isLt)
  have hinjOn : Set.InjOn
      (fun b : Fin m => (⟨b.val / p, hblock b⟩ : Fin L))
      ↑(Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)) := by
    intro b hb b' hb' hgb
    have hval : b.val / p = b'.val / p := congrArg Fin.val hgb
    by_cases hbne : b = b'
    · exact hbne
    · exfalso
      have hmem1 : wOf M1 M2 x b = w :=
        (Finset.mem_filter.mp (Finset.mem_coe.mpr hb)).2
      have hmem2 : wOf M1 M2 x b' = w :=
        (Finset.mem_filter.mp (Finset.mem_coe.mpr hb')).2
      have h1 : M1 b = M1 b' :=
        hcancel _ _ (congrArg Prod.fst (hmem1.trans hmem2.symm))
      exact absurd h1 (hinj b b' hbne hval)
  have hcard := Finset.card_image_of_injOn hinjOn
  calc eta M1 M2 x w
      = (Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)).card := rfl
    _ = ((Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)).image
          (fun b : Fin m => (⟨b.val / p, hblock b⟩ : Fin L))).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin L)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = L := by simp

/-- **FiberBound 计数引理（第二分量承担单射）**：与上引理对称——
q₁ < p、ν₁ = 1 的角落实例由第二分量独立承担单射（R2 笔记 §7 C2 注记）。 -/
lemma eta_le_of_comp2_blockInj {q1 q2 m L p : ℕ} [_nonzeroQ1 : NeZero q1] [_nonzeroQ2 : NeZero q2]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (x : ZMod q1 × ZMod q2)
    (hLp : L * p = m)
    (hcancel : ∀ u v : ZMod q2, x.2 * u = x.2 * v → u = v)
    (hinj : ∀ b b' : Fin m, b ≠ b' → b.val / p = b'.val / p → M2 b ≠ M2 b')
    (w : ZMod q1 × ZMod q2) :
    eta M1 M2 x w ≤ L := by
  have hblock : ∀ b : Fin m, b.val / p < L := fun b =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p L, hLp]; exact b.isLt)
  have hinjOn : Set.InjOn
      (fun b : Fin m => (⟨b.val / p, hblock b⟩ : Fin L))
      ↑(Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)) := by
    intro b hb b' hb' hgb
    have hval : b.val / p = b'.val / p := congrArg Fin.val hgb
    by_cases hbne : b = b'
    · exact hbne
    · exfalso
      have hmem1 : wOf M1 M2 x b = w :=
        (Finset.mem_filter.mp (Finset.mem_coe.mpr hb)).2
      have hmem2 : wOf M1 M2 x b' = w :=
        (Finset.mem_filter.mp (Finset.mem_coe.mpr hb')).2
      have h1 : M2 b = M2 b' :=
        hcancel _ _ (congrArg Prod.snd (hmem1.trans hmem2.symm))
      exact absurd h1 (hinj b b' hbne hval)
  have hcard := Finset.card_image_of_injOn hinjOn
  calc eta M1 M2 x w
      = (Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)).card := rfl
    _ = ((Finset.univ.filter (fun b : Fin m => wOf M1 M2 x b = w)).image
          (fun b : Fin m => (⟨b.val / p, hblock b⟩ : Fin L))).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin L)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = L := by simp

/-! ## 4. 引理 C2 联合版：一个非平凡分量 + x ∈ Q× ⟹ FiberBound -/

/-- **引理 C1+C2+FiberBound（联合版）**：x 的两分量均为 unit（x ∈ Q×）、
ν₁ ν₂ 均为 unit 且阶为 p 的幂、p 素数、L·p = m、至少一个 ν ≠ 1，
则每个纤维 η_w^{x} ≤ L。非平凡分量的投影承担块内单射，另一分量无需任何条件。 -/
lemma fiberBound_of_nontrivial_component {q1 q2 m L p : ℕ}
    [NeZero q1] [NeZero q2] [_nonzeroM : NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (x : ZMod q1 × ZMod q2) (hx1 : IsUnit x.1) (hx2 : IsUnit x.2)
    (_hp : Nat.Prime p) (hLp : L * p = m)
    {ν1 : ZMod q1} {ν2 : ZMod q2}
    (hM1 : ∀ b : Fin m, M1 b = geoSum ν1 b.val)
    (hM2 : ∀ b : Fin m, M2 b = geoSum ν2 b.val)
    (hν1 : IsUnit ν1) (hν2 : IsUnit ν2)
    (hν1pow : ∃ a : ℕ, ν1 ^ (p ^ a) = 1) (hν2pow : ∃ a : ℕ, ν2 ^ (p ^ a) = 1)
    (hne : ν1 ≠ 1 ∨ ν2 ≠ 1)
    (w : ZMod q1 × ZMod q2) :
    eta M1 M2 x w ≤ L := by
  rcases hne with hne1 | hne2
  · refine eta_le_of_comp1_blockInj M1 M2 x hLp
      (fun u v hc => IsUnit.mul_right_injective hx1 hc) ?_ w
    intro b b' hbne hblk
    by_contra hc
    rw [hM1, hM1] at hc
    exact absurd hc (geoSum_fin_block_inj _hp hν1 hne1 hν1pow hbne hblk)
  · refine eta_le_of_comp2_blockInj M1 M2 x hLp
      (fun u v hc => IsUnit.mul_right_injective hx2 hc) ?_ w
    intro b b' hbne hblk
    by_contra hc
    rw [hM2, hM2] at hc
    exact absurd hc (geoSum_fin_block_inj _hp hν2 hne2 hν2pow hbne hblk)

/-! ## 5. Prop 41′ 无假设版本 -/

/-- **Prop 41′（无 FiberBound 假设版本）**：M1、M2 是几何和序列
（M_i(b) = ∑_{j<b} ν_i^j），ν₁ ν₂ 均为 unit 且阶为 p 的幂（论文实例
ν_{t,i} = µ_i^{p^t}、µ_i^{p^k} = 1 时自动成立），p 素数、L·p = m、
至少一个分量 ν ≠ 1，则 `P_succ ≥ φ(q₁)φ(q₂)p/(q₁q₂)²`。
证明：引理 C1（块内单射）+ C2（联合，取非平凡分量投影）+ FiberBound 引理
给 `Prop41Lean.FiberBound`，接入已证的 `psuccFormula_ge_of_fiberBound`
（其内部为 C3 权重不等式 + Q× 求和）。 -/
theorem prop41_statement_of_nontrivial_component {q1 q2 m L p : ℕ}
    [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hp : Nat.Prime p) (hLp : L * p = m)
    {ν1 : ZMod q1} {ν2 : ZMod q2}
    (hM1 : ∀ b : Fin m, M1 b = geoSum ν1 b.val)
    (hM2 : ∀ b : Fin m, M2 b = geoSum ν2 b.val)
    (hν1 : IsUnit ν1) (hν2 : IsUnit ν2)
    (hν1pow : ∃ a : ℕ, ν1 ^ (p ^ a) = 1) (hν2pow : ∃ a : ℕ, ν2 ^ (p ^ a) = 1)
    (hne : ν1 ≠ 1 ∨ ν2 ≠ 1) :
    Prop41_statement M1 M2 p := by
  have hfib : Prop41Lean.FiberBound q1 q2 m L M1 M2 := by
    intro x hxw w
    obtain ⟨hc1, hc2⟩ := (Finset.mem_filter.mp hxw).2
    have hx1 : IsUnit x.1 := by
      have h := (ZMod.isUnit_iff_coprime x.1.val q1).mpr (Nat.Coprime.symm hc1)
      simpa using h
    have hx2 : IsUnit x.2 := by
      have h := (ZMod.isUnit_iff_coprime x.2.val q2).mpr (Nat.Coprime.symm hc2)
      simpa using h
    exact fiberBound_of_nontrivial_component M1 M2 x hx1 hx2 hp hLp hM1 hM2 hν1 hν2
      hν1pow hν2pow hne w
  exact psuccFormula_ge_of_fiberBound M1 M2 hp.pos hLp hfib

/-- **Prop 41′ 的论文实例形状**：m = p^a（a = k−t ≥ 1，即 m_t = p^{k−t}）、
L = p^{a−1} = m_t/p，ν 的 p-幂次前提直接取指数 p^a（实例 ν_{t,i} = µ_i^{p^t}、
µ_i^{p^{t+a}} = 1 时 ν_{t,i}^{p^a} = µ_i^{p^k} = 1 自动成立）。 -/
theorem prop41_statement_pow_instance {q1 q2 m p a : ℕ}
    [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (hp : Nat.Prime p) (ha : 1 ≤ a) (hm : m = p ^ a)
    {ν1 : ZMod q1} {ν2 : ZMod q2}
    (hM1 : ∀ b : Fin m, M1 b = geoSum ν1 b.val)
    (hM2 : ∀ b : Fin m, M2 b = geoSum ν2 b.val)
    (hν1 : IsUnit ν1) (hν2 : IsUnit ν2)
    (hν1pow : ν1 ^ (p ^ a) = 1) (hν2pow : ν2 ^ (p ^ a) = 1)
    (hne : ν1 ≠ 1 ∨ ν2 ≠ 1) :
    Prop41_statement M1 M2 p := by
  refine prop41_statement_of_nontrivial_component M1 M2 hp (L := p ^ (a - 1)) ?_ hM1 hM2
    hν1 hν2 ⟨a, hν1pow⟩ ⟨a, hν2pow⟩ hne
  have hkey : p ^ (a - 1) * p = p ^ a := by
    rw [← Nat.pow_succ p (a - 1)]
    congr 1
    omega
  rw [hm]
  exact hkey

/-- 块内计数序列本身：`blockSeq ν m b = geoSum ν b.val`。 -/
def blockSeq {q : ℕ} (ν : ZMod q) (m : ℕ) : Fin m → ZMod q :=
  fun b => geoSum ν b.val

/-- **Prop 41′ 的具体实例版**：M1、M2 就是几何和序列 `blockSeq ν` 本身，
无需提供 hM1/hM2 接口前提。 -/
theorem prop41_statement_concrete {q1 q2 m L p : ℕ}
    [NeZero q1] [NeZero q2] [NeZero m]
    (hp : Nat.Prime p) (hLp : L * p = m)
    {ν1 : ZMod q1} {ν2 : ZMod q2}
    (hν1 : IsUnit ν1) (hν2 : IsUnit ν2)
    (hν1pow : ∃ a : ℕ, ν1 ^ (p ^ a) = 1) (hν2pow : ∃ a : ℕ, ν2 ^ (p ^ a) = 1)
    (hne : ν1 ≠ 1 ∨ ν2 ≠ 1) :
    Prop41_statement (blockSeq ν1 m) (blockSeq ν2 m) p :=
  prop41_statement_of_nontrivial_component _ _ hp hLp
    (fun _ => rfl) (fun _ => rfl) hν1 hν2 hν1pow hν2pow hne

end G2C12
