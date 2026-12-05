module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Lean.Util.CollectAxioms

/-!
# Exact spherical-cap checks for the NoFourMUBS phase atlas
oq_supports: mub6

Coordinates and heights are taken from the original seed records, with a positive
denominator clearing the exact dyadic height. Indices are zero based.
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas

/-- An integer normal and a rational height, stored with its positive denominator. -/
structure Cap where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  num : ℤ
  den : ℕ
  deriving DecidableEq

/-- The original closed cap in physical coordinates at radius `r`, without division. -/
def Cap.Hits (c : Cap) (r : ℝ) (w : Fin 4 → ℝ) : Prop :=
  c.num * r ≤ c.den * (c.a * w 0 + c.b * w 1 + c.c * w 2 + c.d * w 3)

/-- At least one of the listed spherical caps contains the point. -/
def HitsSome (r : ℝ) (w : Fin 4 → ℝ) : List Cap → Prop
  | [] => False
  | c :: cs => c.Hits r w ∨ HitsSome r w cs

/-- Cap lists supply exactly the sphere-cover part of a seed boundary record. -/
def CoversSphere (caps : List Cap) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ w : Fin 4 → ℝ,
    w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = r ^ 2 → HitsSome r w caps

/-- A hit of a list names one of its actual caps. -/
theorem HitsSome.exists_mem {r : ℝ} {w : Fin 4 → ℝ} {caps : List Cap}
    (h : HitsSome r w caps) : ∃ cap ∈ caps, cap.Hits r w := by
  induction caps with
  | nil => exact False.elim h
  | cons a cs ih =>
    rcases h with ha | hs
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨b, hb, hw⟩ := ih hs
      exact ⟨b, List.mem_cons_of_mem a hb, hw⟩

/-- Extract a published cap on the boundary sphere in the exact norm used by SeedAtlas.wnorm. -/
theorem CoversSphere.exists_cap {caps : List Cap} (hc : CoversSphere caps)
    {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ} (hw : Real.sqrt (∑ i, w i ^ 2) = r) :
    ∃ cap ∈ caps, cap.Hits r w := by
  have e := congrArg (fun x : ℝ => x ^ 2) hw
  have hn : 0 ≤ ∑ i : Fin 4, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  change Real.sqrt (∑ i, w i ^ 2) ^ 2 = r ^ 2 at e
  rw [Real.sq_sqrt hn] at e
  exact (hc r hr w (by simpa [Fin.sum_univ_succ, add_assoc] using e)).exists_mem

/-- A physical boundary hit supplies the homogeneous unit-sphere and cap inequalities
used by the rational Gram certificate. -/
theorem Cap.normalized_hit (c : Cap) {r : ℝ} (hr : 0 < r) (hd : 0 < c.den)
    {w : Fin 4 → ℝ} (hw : ∑ i, w i ^ 2 = r ^ 2) (hit : c.Hits r w) :
    let z : Fin 5 → ℝ := Fin.snoc (fun i : Fin 4 => w i / r) 1
    let normal : Fin 5 → ℚ := ![c.a, c.b, c.c, c.d, -(c.num : ℚ) / c.den]
    (∑ i, (z i) ^ 2 = 2) ∧ z 4 = 1 ∧ 0 ≤ ∑ i, (normal i : ℝ) * z i := by
  dsimp only
  have unit : ∑ i : Fin 4, (w i / r) ^ 2 = 1 := by
    simp_rw [div_pow]
    rw [← Finset.sum_div, hw, div_self (pow_ne_zero 2 hr.ne')]
  have den : (0 : ℝ) < c.den := by exact_mod_cast hd
  have hit' : (c.num : ℝ) * r ≤
      (c.den : ℝ) * (c.a * w 0 + c.b * w 1 + c.c * w 2 + c.d * w 3) := hit
  have scaled : (c.num : ℝ) / c.den ≤
      (c.a * w 0 + c.b * w 1 + c.c * w 2 + c.d * w 3) / r := by
    exact (div_le_div_iff₀ den hr).2 (by simpa only [mul_comm] using hit')
  have last : Fin.snoc (α := fun _ : Fin 5 => ℝ) (fun i : Fin 4 => w i / r) 1 (4 : Fin 5) = 1 :=
    Fin.snoc_last _ _
  refine ⟨?_, last, ?_⟩
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, unit]
    change (1 : ℝ) + Fin.snoc (α := fun _ : Fin 5 => ℝ) (fun i : Fin 4 => w i / r) 1 (4 : Fin 5) ^ 2 = 2
    rw [last]
    norm_num
  · rw [Fin.sum_univ_castSucc]
    rw [Fin.sum_univ_four]
    change 0 ≤ ((c.a : ℚ) : ℝ) * (w 0 / r) + ((c.b : ℚ) : ℝ) * (w 1 / r) +
      ((c.c : ℚ) : ℝ) * (w 2 / r) + ((c.d : ℚ) : ℝ) * (w 3 / r) +
      ((-(c.num : ℚ) / c.den : ℚ) : ℝ) * 1
    simp only [Rat.cast_neg, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, mul_one]
    simp only [← mul_div_assoc, ← add_div, neg_div]
    simpa only [sub_eq_add_neg] using sub_nonneg.mpr scaled

#print axioms Cap.normalized_hit
run_cmd do
  for ax in ← Lean.collectAxioms ``Cap.normalized_hit do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

/-- An interval bound on either sign gives a quadratic bound by multiplication. -/
private theorem sq_le_of_bounds {w u : ℝ} (hl : 0 ≤ u + w) (hu : 0 ≤ u - w) :
    w ^ 2 ≤ u ^ 2 := by
  nlinarith only [mul_nonneg hl hu]

/-- The 6 exact cap inequalities from seed 2747, in published order. -/
def seed2747Caps : List Cap :=
  [⟨-631580090, 325152067, 211254343, -776965785, 8854437157872597, 274877906944⟩,
   ⟨666942135, -294298353, -11441432, 788268524, 5052521092706851, 8388608⟩,
   ⟨-214687937, -811720304, 669074749, 16724875, 8854437150793705, 274877906944⟩,
   ⟨201255006, 1023153668, -47690689, 251595106, 2213609289186439, 68719476736⟩,
   ⟨336059378, -204166197, -813659382, -579879448, 4427218579728851, 137438953472⟩,
   ⟨-802410348, -33497029, -507715521, 500162010, 4427218576603577, 137438953472⟩]

/-- At every positive radius, the actual caps of seed 2747 cover the entire boundary sphere. -/
theorem seed2747_covers : CoversSphere seed2747Caps := by
  intro r hr w hw
  by_contra h
  simp [seed2747Caps, HitsSome, Cap.Hits, not_or] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have b0 : w 0 ^ 2 ≤ ((34 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4, h5]
  have b1 : w 1 ^ 2 ≤ ((18 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4, h5]
  have b2 : w 2 ^ 2 ≤ ((12 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4, h5]
  have b3 : w 3 ^ 2 ≤ ((42 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4, h5]
  nlinarith only [hw, sq_pos_of_pos hr, b0, b1, b2, b3]

/-- The 5 exact cap inequalities from seed 2762, in published order. -/
def seed2762Caps : List Cap :=
  [⟨808100988, -409750571, 570973334, 77383587, 8854437156573355, 274877906944⟩,
   ⟨-394718282, -874216040, -377007445, 301215345, 1220997118212435, 16777216⟩,
   ⟨-968038453, 129842612, 401707471, -193894462, 1004384221135735, 33554432⟩,
   ⟨-35824588, 398434886, 204514432, 975223868, 4901580642816267, 67108864⟩,
   ⟨-87687487, 143817439, -659204628, -830661310, 5839463122471863, 67108864⟩]

/-- At every positive radius, the actual caps of seed 2762 cover the entire boundary sphere. -/
theorem seed2762_covers : CoversSphere seed2762Caps := by
  intro r hr w hw
  by_contra h
  simp [seed2762Caps, HitsSome, Cap.Hits, not_or] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have b0 : w 0 ^ 2 ≤ ((25 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4]
  have b1 : w 1 ^ 2 ≤ ((54 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4]
  have b2 : w 2 ^ 2 ≤ ((36 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4]
  have b3 : w 3 ^ 2 ≤ ((18 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4]
  nlinarith only [hw, sq_pos_of_pos hr, b0, b1, b2, b3]

/-- The 6 exact cap inequalities from seed 2763, in published order. -/
def seed2763Caps : List Cap :=
  [⟨814716914, -427417170, 543838030, 103501759, 1106804644207543, 34359738368⟩,
   ⟨-502014589, 770724851, 135693422, -537097157, 3330687605718503, 8388608⟩,
   ⟨491726084, 880204060, -111819245, 351943508, 4668484411182917, 67108864⟩,
   ⟨-363248228, -880354162, -390785182, 305345248, 19675079831337, 262144⟩,
   ⟨509849900, -18208949, -647026614, -688476273, 8301267193199007, 67108864⟩,
   ⟨-833040999, -422877827, 438523399, 296371003, 4600277465515171, 134217728⟩]

/-- At every positive radius, the actual caps of seed 2763 cover the entire boundary sphere. -/
theorem seed2763_covers : CoversSphere seed2763Caps := by
  intro r hr w hw
  by_contra h
  simp [seed2763Caps, HitsSome, Cap.Hits, not_or] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have b0 : w 0 ^ 2 ≤ ((44 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4, h5]
  have b1 : w 1 ^ 2 ≤ ((29 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4, h5]
  have b2 : w 2 ^ 2 ≤ ((48 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4, h5]
  have b3 : w 3 ^ 2 ≤ ((52 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4, h5]
  nlinarith only [hw, sq_pos_of_pos hr, b0, b1, b2, b3]

/-- The 5 exact cap inequalities from seed 2772, in published order. -/
def seed2772Caps : List Cap :=
  [⟨214327049, -710306402, 214751938, -745876559, 8854437156105665, 274877906944⟩,
   ⟨919052353, -421575645, -305050500, 193603836, 2741764610536269, 4194304⟩,
   ⟨-214534474, 734978976, -573942486, -487126669, 8854437155290399, 274877906944⟩,
   ⟨131621455, -572880473, 519739924, 732990909, 8854437157033113, 274877906944⟩,
   ⟨775397374, 511543861, 526579975, -112768899, 2213609288248707, 68719476736⟩]

/-- At every positive radius, the actual caps of seed 2772 cover the entire boundary sphere. -/
theorem seed2772_covers : CoversSphere seed2772Caps := by
  intro r hr w hw
  by_contra h
  simp [seed2772Caps, HitsSome, Cap.Hits, not_or] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have b0 : w 0 ^ 2 ≤ ((46 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4]
  have b1 : w 1 ^ 2 ≤ ((20 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4]
  have b2 : w 2 ^ 2 ≤ ((54 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4]
  have b3 : w 3 ^ 2 ≤ ((16 / 100 : ℝ) * r) ^ 2 := by
    apply sq_le_of_bounds <;> linarith only [hr, h0, h1, h2, h3, h4]
  nlinarith only [hw, sq_pos_of_pos hr, b0, b1, b2, b3]

end QatlibOpenQuestions.MUB6.SeedAtlas
