module

public import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Combining checked T0 atlas shards

oq_supports: mub6
-/

public section

namespace QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

/-- A published T0 index and the target chart map of its source cap. -/
structure Entry where
  seed : ℕ
  cap : ℕ
  group : ℕ
  target : ℕ
  winding : Fin 4 → ℤ
  normal : Fin 5 → ℚ
  image : (Fin 5 → ℝ) → Fin 4 → ℝ

/-- The locator and winding as they appear in the canonical compressed certificate. -/
@[expose] def Entry.key (r : Entry) : ℕ × ℕ × ℕ × ℕ × List ℤ :=
  (r.seed, r.cap, r.group, r.target, [r.winding 0, r.winding 1, r.winding 2, r.winding 3])

/-- The real transfer conclusion for every point of an entry's homogeneous unit cap. -/
@[expose] def Entry.Holds (r : Entry) : Prop := ∀ z : Fin 5 → ℝ, (∑ i, (z i)^2) = 2 →
  z 4 = 1 → 0 ≤ ∑ i, (r.normal i : ℝ) * z i → (∑ i, (r.image z i)^2) < 1

/-- Every member of a finite table of verified caps inherits its real transfer theorem. -/
theorem all_certified (certified : List {r : Entry // r.Holds}) :
    ∀ r ∈ certified.map Subtype.val, r.Holds := by
  intro r hr
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr
  exact c.property

/-- Verified adjacent shards combine on the concatenation, including both endpoints' entries. -/
theorem append_holds {left right : List Entry}
    (hl : ∀ r ∈ left, r.Holds) (hr : ∀ r ∈ right, r.Holds) :
    ∀ r ∈ left ++ right, r.Holds := by
  intro r h
  rcases List.mem_append.mp h with h | h
  · exact hl r h
  · exact hr r h

/-- The real chart inputs used by same-corner transfers in the published atlas. -/
structure RationalChart where
  center : Fin 4 → ℚ
  frame : Fin 4 → Fin 4 → ℚ
  radius : ℚ
  orientation : ℤ

/-- A source-bound affine transfer record. Its target position is defined by its two endpoint maps. -/
structure ChartedEntry where
  seed : ℕ
  cap : ℕ
  group : ℕ
  target : ℕ
  winding : Fin 4 → ℤ
  normal : Fin 5 → ℚ
  sourceChart : RationalChart
  targetChart : RationalChart
  lowerMap : Fin 4 → Fin 5 → ℚ
  upperMap : Fin 4 → Fin 5 → ℚ
  weight : ℝ

/-- The target's normalized coordinates, interpolated in the stored source frame. -/
@[expose] noncomputable def ChartedEntry.asEntry (a : ChartedEntry) : Entry :=
  ⟨a.seed, a.cap, a.group, a.target, a.winding, a.normal, fun z r =>
    (1-a.weight) * (∑ i, (a.lowerMap r i : ℝ) * z i) +
      a.weight * (∑ i, (a.upperMap r i : ℝ) * z i)⟩

/-- The target-frame coordinate of a homogeneous column of an endpoint affine map. -/
@[expose] def RationalChart.column (c : RationalChart) (k : Fin 4 → Fin 5 → ℚ) (i : Fin 4) (j : Fin 5) : ℚ :=
  c.radius * ∑ r, c.frame i r * k r j

/-- Source-frame coordinates, including the actual integer winding in the constant column. -/
@[expose] noncomputable def ChartedEntry.sourceColumn (a : ChartedEntry) (i : Fin 4) (j : Fin 5) : ℝ :=
  if h : j.val < 4 then ((a.sourceChart.radius * a.sourceChart.frame i ⟨j.val, h⟩ : ℚ) : ℝ)
  else ((a.sourceChart.center i - a.targetChart.center i : ℚ) : ℝ) +
    2 * Real.pi * (a.winding i : ℝ)

/-- The checked input geometry and the universal cap inequality for the same target chart. -/
@[expose] def ChartedEntry.Valid (a : ChartedEntry) : Prop :=
  a.sourceChart.orientation = a.targetChart.orientation ∧ 0 < a.sourceChart.radius ∧
  0 < a.targetChart.radius ∧
  (∀ i j, (1-a.weight) * (a.targetChart.column a.lowerMap i j : ℝ) +
    a.weight * (a.targetChart.column a.upperMap i j : ℝ) = a.sourceColumn i j) ∧
  a.asEntry.Holds

/-- Evaluating a homogeneous rational frame column is composition of its two real affine maps. -/
theorem RationalChart.eval_column (c : RationalChart) (k : Fin 4 → Fin 5 → ℚ) (i : Fin 4) (z : Fin 5 → ℝ) :
    (c.radius : ℝ) * (∑ r, (c.frame i r : ℝ) * (∑ j, (k r j : ℝ)*z j)) =
      ∑ j, (c.column k i j : ℝ) * z j := by
  simp only [RationalChart.column, Rat.cast_mul, Rat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- The target chart realizes the original wound input point for every homogeneous vector. -/
theorem ChartedEntry.realizes (a : ChartedEntry) (hv : a.Valid) (z : Fin 5 → ℝ) (i : Fin 4) :
    (a.targetChart.radius : ℝ) * (∑ r, (a.targetChart.frame i r : ℝ) * a.asEntry.image z r) =
      ∑ j, a.sourceColumn i j * z j := by
  have he (r : Fin 4) : (a.targetChart.frame i r : ℝ) * a.asEntry.image z r =
      (1-a.weight) * ((a.targetChart.frame i r : ℝ) * (∑ j, (a.lowerMap r j : ℝ)*z j)) +
      a.weight * ((a.targetChart.frame i r : ℝ) * (∑ j, (a.upperMap r j : ℝ)*z j)) := by
    unfold asEntry
    dsimp
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add,
    mul_left_comm (a.targetChart.radius : ℝ) (1-a.weight), mul_left_comm (a.targetChart.radius : ℝ) a.weight,
    a.targetChart.eval_column, a.targetChart.eval_column, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hv.2.2.2.1 i j]
  ring

/-- Full chart and cap certificates are closed under concatenation of adjacent source intervals. -/
theorem append_valid {left right : List ChartedEntry}
    (hl : ∀ r ∈ left, r.Valid) (hr : ∀ r ∈ right, r.Valid) :
    ∀ r ∈ left ++ right, r.Valid := by
  intro r h
  rcases List.mem_append.mp h with h | h
  · exact hl r h
  · exact hr r h

/-- Every cap point of a valid row has an interior target coordinate with exactly the source's wound phase. -/
theorem ChartedEntry.target_interior (a : ChartedEntry) (hv : a.Valid)
    (x : Fin 4 → ℝ) (hx : ∑ i, (x i)^2 = 1)
    (hc : -(a.normal 4 : ℝ) ≤ ∑ i : Fin 4, (a.normal i.castSucc : ℝ) * x i) :
    ∃ u : Fin 4 → ℝ, Real.sqrt (∑ i, (u i)^2) < (a.targetChart.radius : ℝ) ∧
      ∀ i, (a.targetChart.center i : ℝ) + (∑ j, (a.targetChart.frame i j : ℝ) * u j) =
        (a.sourceChart.center i : ℝ) + (∑ j, (a.sourceChart.frame i j : ℝ) *
          ((a.sourceChart.radius : ℝ) * x j)) + 2 * Real.pi * (a.winding i : ℝ) := by
  let z : Fin 5 → ℝ := Fin.snoc x 1
  have hl : Fin.last 4 = (4 : Fin 5) := by decide
  have he : z 4 = 1 := by
    rw [← hl]
    exact Fin.snoc_last (α := fun _ => ℝ) (1 : ℝ) x
  have hb (i : Fin 4) : z i.castSucc = x i := Fin.snoc_castSucc (α := fun _ => ℝ) 1 x i
  have hunit : ∑ i, (z i)^2 = 2 := by
    rw [Fin.sum_univ_castSucc]
    simp only [hb, hl, he, hx]
    norm_num
  have hcap : 0 ≤ ∑ i, (a.asEntry.normal i : ℝ) * z i := by
    change 0 ≤ ∑ i, (a.normal i : ℝ) * z i
    rw [Fin.sum_univ_castSucc]
    simp only [hb, hl, he, mul_one]
    linarith only [hc]
  have hnorm := hv.2.2.2.2 z hunit he hcap
  have hpos : 0 < (a.targetChart.radius : ℝ) := by exact_mod_cast hv.2.2.1
  refine ⟨fun j => (a.targetChart.radius : ℝ) * a.asEntry.image z j, ?_, ?_⟩
  · rw [Real.sqrt_lt' hpos]
    calc
      ∑ i, ((a.targetChart.radius : ℝ) * a.asEntry.image z i)^2 =
        (a.targetChart.radius : ℝ)^2 * ∑ i, (a.asEntry.image z i)^2 := by simp [mul_pow, Finset.mul_sum]
      _ < _ := by simpa using mul_lt_mul_of_pos_left hnorm (sq_pos_of_pos hpos)
  · intro i
    have hcoord := a.realizes hv z i
    rw [Fin.sum_univ_castSucc (fun j : Fin 5 => a.sourceColumn i j * z j)] at hcoord
    have hsrc (j : Fin 4) : a.sourceColumn i j.castSucc =
        (a.sourceChart.frame i j : ℝ) * (a.sourceChart.radius : ℝ) := by
      simp [sourceColumn, Rat.cast_mul, mul_comm]
    have hconst : a.sourceColumn i (Fin.last 4) =
        (a.sourceChart.center i : ℝ) - (a.targetChart.center i : ℝ) +
        2 * Real.pi * (a.winding i : ℝ) := by simp [sourceColumn]
    simp only [hsrc, hb, hl, he, mul_one, mul_assoc] at hcoord
    rw [hl] at hconst
    rw [hconst] at hcoord
    have e (j : Fin 4) : (a.targetChart.frame i j : ℝ) * ((a.targetChart.radius : ℝ) * a.asEntry.image z j) =
        (a.targetChart.radius : ℝ) * ((a.targetChart.frame i j : ℝ) * a.asEntry.image z j) := by ring
    simp_rw [e, ← Finset.mul_sum]
    linarith only [hcoord]

end QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
