module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedTables
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoBoxProfiles
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-!
# Closed-box refinement for the original Tao phase vector

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.TaoRefined

/-- Coordinates in cycles, including the closed faces of the source box. -/
def InBox (m : Nat) (b : Fin 5 → Nat) (u : Fin 5 → ℝ) : Prop :=
  ∀ i, |u i - TaoBoxes.middle m (b i)| ≤ 1/(2*(m : ℝ))

/-- The six column equations of the actual dephased unbiased vector. -/
def UnbiasedPhases (u : Fin 5 → ℝ) : Prop :=
  ∀ c : Fin 6, Complex.normSq (1 + ∑ i, TaoLinearEdge.phasor
    (u i - (TaoM12.sourceExponent c i : ℝ)/3)) = 6

/-- An excluded column cannot contain a point satisfying the six unbiasedness equations. -/
theorem not_excluded_of_point {m : Nat} {b : Fin 5 → Nat} {u : Fin 5 → ℝ}
    (inside : InBox m b u) (unbiased : UnbiasedPhases u) (c : Fin 6) :
    ¬ TaoBoxes.Excluded (fun i => TaoBoxes.middle m (b i) - (TaoM12.sourceExponent c i : ℝ)/3)
      (1/(2*(m : ℝ))) := by
  intro h
  let offs := fun i => u i - TaoBoxes.middle m (b i)
  have heq (i : Fin 5) : TaoBoxes.middle m (b i) - (TaoM12.sourceExponent c i : ℝ)/3 + offs i =
      u i - (TaoM12.sourceExponent c i : ℝ)/3 := by dsimp [offs]; ring
  apply h offs inside
  simpa only [heq] using unbiased c

/-- A coordinate in a closed parent interval lies in one of its two closed halves. -/
theorem split_coordinate {m b : Nat} (hm : 0 < m) {x : ℝ}
    (h : |x - TaoBoxes.middle m b| ≤ 1/(2*(m : ℝ))) :
    ∃ t : Fin 2, |x - TaoBoxes.middle (2*m) (2*b+t.val)| ≤ 1/(2*((2*m : Nat) : ℝ)) := by
  have hr : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : TaoBoxes.middle (2*m) (2*b) = TaoBoxes.middle m b - 1/(4*(m : ℝ)) := by
    unfold TaoBoxes.middle; push_cast; field_simp; ring
  have hh : TaoBoxes.middle (2*m) (2*b+1) = TaoBoxes.middle m b + 1/(4*(m : ℝ)) := by
    unfold TaoBoxes.middle; push_cast; field_simp; ring
  have half : 1/(2*(m : ℝ)) = 2*(1/(4*(m : ℝ))) := by ring
  have small : 1/(2*((2*m : Nat) : ℝ)) = 1/(4*(m : ℝ)) := by push_cast; ring
  have h' := abs_le.mp h
  rw [half] at h'
  by_cases side : x ≤ TaoBoxes.middle m b
  · refine ⟨0, ?_⟩
    change |x - TaoBoxes.middle (2*m) (2*b+0)| ≤ _
    rw [Nat.add_zero, hl, small, abs_le]
    constructor <;> linarith
  · refine ⟨1, ?_⟩
    change |x - TaoBoxes.middle (2*m) (2*b+1)| ≤ _
    rw [hh, small, abs_le]
    constructor <;> linarith

/-- A base-2 digit tuple gives the publisher's child ordinal, with the first coordinate most significant. -/
def childIndex (b : Fin 5 → Fin 2) : Nat :=
  16*(b 0).val + 8*(b 1).val + 4*(b 2).val + 2*(b 3).val + (b 4).val

theorem childIndex_lt (b : Fin 5 → Fin 2) : childIndex b < 32 := by
  have := (b 0).isLt; have := (b 1).isLt; have := (b 2).isLt
  have := (b 3).isLt; have := (b 4).isLt; unfold childIndex; omega

theorem childIndex_digit (b : Fin 5 → Fin 2) (i : Fin 5) :
    component 2 (childIndex b) i = (b i).val := by
  have h0 := (b 0).isLt; have h1 := (b 1).isLt; have h2 := (b 2).isLt
  have h3 := (b 3).isLt; have h4 := (b 4).isLt
  fin_cases i <;> norm_num [component, childIndex] <;> omega

/-- Use the exact retained parent slot and the five child bits to choose a tested source position. -/
theorem source_child (s : Level) (m : Nat) (hm : 0 < m) (hs : s.m = 2*m)
    {k : Nat} (hk : k < s.parents) {u : Fin 5 → ℝ}
    (hp : InBox m (component m (s.parentCode k)) u) :
    ∃ n, n < 32*s.parents ∧ InBox s.m (originalDigit s n) u := by
  choose bits h using fun i => split_coordinate hm (hp i)
  let n := 32*k + childIndex bits
  have hc := childIndex_lt bits
  have hq : n/32 = k := by dsimp [n]; omega
  have hr : n%32 = childIndex bits := by dsimp [n]; omega
  refine ⟨n, by dsimp [n]; omega, ?_⟩
  intro i
  have digit : originalDigit s n i = 2*component m (s.parentCode k) i + (bits i).val := by
    simp [originalDigit, hs, hq, hr, childIndex_digit]
  rw [digit, hs]
  exact h i

/-- The same integer encoder is used for the published payload and for recovered box midpoints. -/
def radixCode (m : Nat) (b : Fin 5 → Nat) : Nat :=
  ∑ i : Fin 5, b i * m^(4-i.val)

theorem decode_source {m : Nat} (hm : m = 12 ∨ m = 24 ∨ m = 48 ∨ m = 96)
    (b : Fin 5 → Nat) (hb : ∀ i, b i < m) (j : Fin 5) :
    component m (radixCode m b) j = b j := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4
  rcases hm with h | h | h | h <;> subst m <;> fin_cases j <;>
    norm_num [component, radixCode, Fin.sum_univ_succ] <;> omega

theorem digit_lt {s : Level} (hs : s.m = 24 ∨ s.m = 48 ∨ s.m = 96)
    (n : Nat) (i : Fin 5) : originalDigit s n i < s.m := by
  have hbit : component 2 (n%32) i < 2 := Nat.mod_lt _ (by decide)
  have hpos : 0 < s.m/2 := by omega
  have hparent : component (s.m/2) (s.parentCode (n/32)) i < s.m/2 := Nat.mod_lt _ hpos
  change 2*component (s.m/2) (s.parentCode (n/32)) i + component 2 (n%32) i < s.m
  omega

/-- Recover a point in the actual retained row from an exact integer candidate classification. -/
theorem kept_contains {s : Level} (hs : s.m = 24 ∨ s.m = 48 ∨ s.m = 96)
    (n k : Nat) (h : s.keptCode k = originalCode s n) {u : Fin 5 → ℝ}
    (hp : InBox s.m (originalDigit s n) u) : InBox s.m (component s.m (s.keptCode k)) u := by
  intro i
  have digits := decode_source (Or.inr hs) (originalDigit s n) (digit_lt hs n) i
  rw [h]
  change |u i - TaoBoxes.middle s.m (component s.m (radixCode s.m (originalDigit s n)) i)| ≤ _
  rw [digits]
  exact hp i

/-- The per-position physical certificate produced by combining the integer map and template proofs. -/
def PhysicalClassification (s : Level) : Prop :=
  ∀ n, n < 32*s.parents →
    (∃ k, k < s.kept ∧ s.keptCode k = originalCode s n) ∨
      ∃ c : Fin 6, TaoBoxes.Excluded (fun i => TaoBoxes.middle s.m (originalDigit s n i) -
        (TaoM12.sourceExponent c i : ℝ)/3) (1/(2*(s.m : ℝ)))

/-- One physical refinement: every unbiased point from a retained parent reaches a genuine retained child. -/
theorem retain_child {s : Level} (grid : s.m = 24 ∨ s.m = 48 ∨ s.m = 96)
    (m : Nat) (hm : 0 < m) (hs : s.m = 2*m) (verified : PhysicalClassification s)
    {u : Fin 5 → ℝ} (unbiased : UnbiasedPhases u) {k : Nat} (hk : k < s.parents)
    (parent : InBox m (component m (s.parentCode k)) u) :
    ∃ j, j < s.kept ∧ InBox s.m (component s.m (s.keptCode j)) u := by
  obtain ⟨n, hn, hc⟩ := source_child s m hm hs hk parent
  rcases verified n hn with ⟨j, hj, he⟩ | ⟨c, hex⟩
  · exact ⟨j, hj, kept_contains grid n j he hc⟩
  · exact (not_excluded_of_point hc unbiased c hex).elim

/-- The true parent functions are shared across all three source arrays.
    Thus an M=12 retained input satisfying all six columns reaches a specific one of the 6,270 terminal cells. -/
theorem from_twelve_to_terminal (h24 : PhysicalClassification level24)
    (h48 : PhysicalClassification level48) (h96 : PhysicalClassification level96)
    {u : Fin 5 → ℝ} (hu : UnbiasedPhases u) {k : Fin 24240}
    (hk : InBox 12 (component 12 (TaoM12.retainedId k)) u) :
    ∃ j : Fin 6270, InBox 96 (component 96 (level96.keptCode j.val)) u := by
  obtain ⟨k24, h24k, box24⟩ := retain_child (s := level24) (Or.inl rfl) 12 (by decide) rfl h24 hu k.isLt hk
  obtain ⟨k48, h48k, box48⟩ := retain_child (s := level48) (Or.inr (Or.inl rfl)) 24 (by decide) rfl h48 hu h24k box24
  obtain ⟨k96, h96k, box96⟩ := retain_child (s := level96) (Or.inr (Or.inr rfl)) 48 (by decide) rfl h96 hu h48k box48
  exact ⟨⟨k96, h96k⟩, box96⟩

run_cmd do
  for n in [``source_child, ``decode_source, ``from_twelve_to_terminal] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.TaoRefined
