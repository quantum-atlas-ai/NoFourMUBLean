/-
G31MBijective.lean —— R35 / 订正 R33-1（「`M` 恒为双射」是错的）。

对应 `routes/R35-m-bijective.md`：

  §1  **望远镜恒等式**：`M(b+d) = M(b) + ν^b·M(d)`（`M_add`）。
      这是整个充要条件的枢纽；它只要求 `ν` 是单位，不要求任何双射性。
  §2  **主判定**（定理 R35-A）：`M` 在 `[0,m)` 上单射
      ⟺ 不存在 `0<d<m` 使 `M(d)=0`（`inj_iff`）。
      若进一步已知零集 `= per` 的倍数（R18-A3 的 `per`），则
      `M` 在 `[0,m)` 上单射 ⟺ `m ≤ per`（`per_criterion`）。
  §3  **反例代数核**（`q=4, ν=3`，区 II 的 `(p,a,f)=(2,2,1)` 边界）：
      `M(0)=0, M(1)=1, M(2)=0`（`M4_0/1/2`），故 `M(0)=M(2)`；
      `M` 在 `[0,4)` 上不是单射（`not_inj_q4`），但 `[0,2)` 上是（`inj_fin2`）。
      更一般地 `M(2k)=0`、`M(2k+1)=1`（`M4_two_mul`、`M4_two_mul_add_one`），
      零集恰为偶数（`M4_zero_iff`），即 `per(4,3)=2`；于是主判定给出
      `m ≤ 2` 单射、`m ≥ 3` 不单射（`per_two_q4`、`not_inj_q4`）。
  §4  **R26-A 闭式在边界失败**：`n=1,x=(1,1),m=4` 时
      `#{b<4 : M(b)=0} = 2`（`fiber_zero_card`），而闭式 `q₂ⁿ/|S_x| = 4/4 = 1`
      （`r26a_value`），两者不等（`r26a_mismatch`）。
  §5  **修正判定表的代数部分**：G0 需分裂。除 `(p,a,f)=(2,2,1)` 外，
      区 II 的 `per(q,ν)=q`，G0 闭式成立；边界上 G0 的「两值闭式」失败，
      正确形式是 `η_w=(m/2)^n·N_bin(w)`（本文只机检其 `m=4` 的纤维基数差，
      一般 `n` 的组合恒等式留给 `r35_m_bijective.py` 的 T5 数值）。

本文件只形式化**算术与计数内核**；不形式化 R18-A3 的 CRT+LTE 闭式本身
（只为 `q=4,ν=3` 给出 `per=2` 的初等证明），不含复杂度陈述。

公理审计：文件末 `#print axioms` 逐条应为
`[propext, Classical.choice, Quot.sound]`，无 `sorryAx`。
-/
module

public import Mathlib.Tactic

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

namespace MBijective

/-! ### 1. `M^{(b)} = ∑_{j<b} ν^j` 与望远镜恒等式 -/

/-- 数字表的定义：`M ν b = ∑_{j<b} ν^j`。 -/
def M {R : Type*} [CommSemiring R] (ν : R) (b : ℕ) : R :=
  (Finset.range b).sum (fun j => ν ^ j)

theorem M_zero {R : Type*} [CommSemiring R] (ν : R) : M ν 0 = 0 := by
  simp [M]

/-- **望远镜恒等式（引理 R18-A1 / R35-0）**：
    `M(b+d) = M(b) + ν^b · M(d)`。差只通过 `d` 依赖两个下标。 -/
theorem M_add {R : Type*} [CommSemiring R] (ν : R) (b d : ℕ) :
    M ν (b + d) = M ν b + ν ^ b * M ν d := by
  rw [M, Finset.sum_range_add]
  congr 1
  rw [M, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]

/-! ### 2. 单射的充要条件 -/

/-- **定理 R35-A（无零 ⟺ 单射）**：设 `ν` 是单位。则
    `M` 在 `[0,m)` 上单射 ⟺ 不存在 `0<d<m` 使 `M(d)=0`。

    `→`：若 `M(d)=0`（`0<d<m`），则 `M(0)=0=M(d)` 而 `0≠d`。
    `←`：若 `M(a)=M(b)`、`a≤b`，由望远镜 `ν^a·M(b-a)=0`；
    因 `ν^a` 是单位，`M(b-a)=0`，与假设矛盾。 -/
theorem inj_iff {R : Type*} [CommRing R] (ν : R) (hν : IsUnit ν) (m : ℕ) :
    (∀ a b, a < m → b < m → M ν a = M ν b → a = b) ↔
      (∀ d, 0 < d → d < m → M ν d ≠ 0) := by
  constructor
  · intro hinj d hd hdm hzero
    have hsame : M ν 0 = M ν d := by rw [M_zero ν, hzero]
    have heq : 0 = d := hinj 0 d (by omega) hdm hsame
    omega
  · intro hno a b ha hb hab
    rcases le_total a b with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have hd : d < m := by omega
      by_cases hd0 : d = 0
      · omega
      · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
        have hEq : M ν (a + d) = M ν a := hab.symm
        rw [M_add] at hEq
        have hprod : ν ^ a * M ν d = 0 := by
          have := congrArg (fun z => z - M ν a) hEq
          simpa [add_comm, add_left_comm, add_assoc] using this
        have hunit : IsUnit (ν ^ a) := hν.pow a
        have hzero : M ν d = 0 := hunit.mul_right_eq_zero.mp hprod
        exact absurd hzero (hno d hdpos hd)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have hd : d < m := by omega
      by_cases hd0 : d = 0
      · omega
      · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
        have hEq : M ν (b + d) = M ν b := hab
        rw [M_add] at hEq
        have hprod : ν ^ b * M ν d = 0 := by
          have := congrArg (fun z => z - M ν b) hEq
          simpa [add_comm, add_left_comm, add_assoc] using this
        have hunit : IsUnit (ν ^ b) := hν.pow b
        have hzero : M ν d = 0 := hunit.mul_right_eq_zero.mp hprod
        exact absurd hzero (hno d hdpos hd)

/-- **定理 R35-A′（`per` 判据）**：若零集恰为 `per` 的正倍数
    （即 R18-A3 的 `Z_q = per·ℤ_{≥1}`），则
    `M` 在 `[0,m)` 上单射 ⟺ `m ≤ per`。 -/
theorem per_criterion {R : Type*} [CommRing R] (ν : R) (hν : IsUnit ν)
    (per m : ℕ) (hper : 0 < per)
    (hZ : ∀ d, 0 < d → (M ν d = 0 ↔ per ∣ d)) :
    (∀ a b, a < m → b < m → M ν a = M ν b → a = b) ↔ m ≤ per := by
  rw [inj_iff ν hν m]
  constructor
  · intro h
    by_contra hnot
    have hlt : per < m := Nat.lt_of_not_ge hnot
    have hzero : M ν per = 0 := (hZ per hper).mpr (dvd_refl per)
    exact h per hper hlt hzero
  · intro hm d hd hdm hzero
    have hdvd : per ∣ d := (hZ d hd).mp hzero
    have hle : per ≤ d := Nat.le_of_dvd hd hdvd
    omega

/-! ### 3. 反例代数核：`q = 4, ν = 3`（区 II 的 `(p,a,f)=(2,2,1)` 边界） -/

theorem M4_0 : M (3 : ZMod 4) 0 = 0 := M_zero _
theorem M4_1 : M (3 : ZMod 4) 1 = 1 := by decide
theorem M4_2 : M (3 : ZMod 4) 2 = 0 := by decide
theorem M4_3 : M (3 : ZMod 4) 3 = 1 := by decide
theorem M4_4 : M (3 : ZMod 4) 4 = 0 := by decide

/-- `M(2k) = 0`（`q=4, ν=3`）：由 `M(2)=0` 与望远镜归纳。 -/
theorem M4_two_mul (k : ℕ) : M (3 : ZMod 4) (2 * k) = 0 := by
  induction k with
  | zero => simp [M]
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h, M_add, ih, M4_2, mul_zero, add_zero]

/-- `M(2k+1) = 1`（`q=4, ν=3`）：`M(2k+1)=M(2k)+3^{2k}·M(1)`，且 `3²=1`。 -/
theorem M4_two_mul_add_one (k : ℕ) : M (3 : ZMod 4) (2 * k + 1) = 1 := by
  rw [M_add, M4_two_mul, zero_add, M4_1, mul_one]
  have h32 : (3 : ZMod 4) ^ 2 = 1 := by decide
  rw [pow_mul, h32, one_pow]

/-- **零集恰为偶数**：`q=4, ν=3` 时 `M(d)=0 ↔ 2∣d`，即 `per(4,3)=2`。 -/
theorem M4_zero_iff (d : ℕ) : M (3 : ZMod 4) d = 0 ↔ 2 ∣ d := by
  have h2 := Nat.mod_two_eq_zero_or_one d
  rcases h2 with h | h
  · have hd : d = 2 * (d / 2) := by omega
    rw [hd, M4_two_mul]
    exact ⟨fun _ => ⟨d / 2, rfl⟩, fun _ => rfl⟩
  · have hd : d = 2 * (d / 2) + 1 := by omega
    rw [hd, M4_two_mul_add_one]
    constructor
    · intro hcontra
      exact absurd hcontra (by decide : (1 : ZMod 4) ≠ 0)
    · intro hdvd
      exfalso
      obtain ⟨c, hc⟩ := hdvd
      omega

theorem isUnit_three_four : IsUnit (3 : ZMod 4) := by
  refine ⟨⟨3, 3, ?_, ?_⟩, rfl⟩ <;> decide

/-- **边界判据**：`q=4, ν=3` 时 `M` 在 `[0,4)` 上单射 ⟺ `4 ≤ 2`（假）。 -/
theorem per_two_q4 :
    (∀ a b, a < 4 → b < 4 → M (3 : ZMod 4) a = M (3 : ZMod 4) b → a = b) ↔ 4 ≤ 2 :=
  per_criterion (3 : ZMod 4) isUnit_three_four 2 4 (by norm_num)
    (fun d _ => M4_zero_iff d)

/-- **反例**：`M` 在 `[0,4)` 上不是单射（`0` 与 `2` 碰撞）。 -/
theorem not_inj_q4 :
    ¬ (∀ a b, a < 4 → b < 4 → M (3 : ZMod 4) a = M (3 : ZMod 4) b → a = b) := by
  intro h
  have h42 : 4 ≤ 2 := per_two_q4.mp h
  omega

/-- 正面边界：`M` 在 `[0,2)` 上是单射。 -/
theorem inj_fin2 : Function.Injective (fun b : Fin 2 => M (3 : ZMod 4) b) := by
  decide

/-! ### 4. R26-A 闭式在边界的失败（纤维基数） -/

/-- `n=1, x=(1,1), m=4`：`M(b)=0` 的 `b` 有 `2` 个。 -/
theorem fiber_zero_card : Fintype.card {b : Fin 4 // M (3 : ZMod 4) b = 0} = 2 := by
  decide

/-- 同一实例：`M(b)=1` 的 `b` 也有 `2` 个。 -/
theorem fiber_one_card : Fintype.card {b : Fin 4 // M (3 : ZMod 4) b = 1} = 2 := by
  decide

/-- R26-A 的闭式在 `m=q₂=4, n=1` 给出 `q₂ⁿ/|S_x| = 4/4 = 1`。 -/
theorem r26a_value : ((4 : ℚ) / 4) = 1 := by norm_num

/-- **闭式失败**：真实纤维 `2` 不等于闭式值 `1`。 -/
theorem r26a_mismatch :
    (Fintype.card {b : Fin 4 // M (3 : ZMod 4) b = 0} : ℚ) ≠ (4 : ℚ) / 4 := by
  rw [fiber_zero_card, r26a_value]
  norm_num

/-! ### 5. 公理审计 -/

#print axioms M_zero
#print axioms M_add
#print axioms inj_iff
#print axioms per_criterion
#print axioms M4_two_mul
#print axioms M4_two_mul_add_one
#print axioms M4_zero_iff
#print axioms per_two_q4
#print axioms not_inj_q4
#print axioms inj_fin2
#print axioms fiber_zero_card
#print axioms r26a_mismatch

end MBijective
