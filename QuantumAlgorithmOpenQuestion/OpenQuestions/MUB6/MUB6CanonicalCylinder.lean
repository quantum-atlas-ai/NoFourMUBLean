import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6CanonicalCenters
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Certificate

/-! A concrete rational cylindrical exclusion rule on the lossless 132-real domain. -/
namespace QuantumAlgorithm.MUBReducedCover.Canonical
open MUB

def halfWidth : ℚ := 1 / 1000000000000000

/-- Check only the 82 real coordinates of P and Y; Z is entirely unrestricted. -/
def rejectCanonical (b : Box Coordinate) (_ : Unit) : Bool :=
  decide (∀ a : ActiveSlot, ∀ part : Bool,
    center a part - halfWidth ≤ b.lower (activeSlot a,part) ∧
    b.upper (activeSlot a,part) ≤ center a part + halfWidth)

private theorem active_value (t : Reduced) (a : ActiveSlot) (part : Bool) :
    coordinates t (activeSlot a,part) =
      if part then (value t (activeSlot a)).im else (value t (activeSlot a)).re := rfl

private theorem checked_component_bound (b : Box Coordinate) (t : Reduced)
    (hc : rejectCanonical b () = true) (hb : b.Contains (coordinates t))
    (a : ActiveSlot) (part : Bool) :
    |coordinates t (activeSlot a,part) -
      (if part then (target a).im else (target a).re)| ≤
        (halfWidth : ℝ) + (centerError : ℝ) := by
  have ht := (of_decide_eq_true hc) a part
  have hl : (center a part : ℝ) - (halfWidth : ℝ) ≤
      (b.lower (activeSlot a,part) : ℝ) := by exact_mod_cast ht.1
  have hu : (b.upper (activeSlot a,part) : ℝ) ≤
      (center a part : ℝ) + (halfWidth : ℝ) := by exact_mod_cast ht.2
  have hmid : |coordinates t (activeSlot a,part) - (center a part : ℝ)| ≤
      (halfWidth : ℝ) := by
    rw [abs_le]
    have hx := hb (activeSlot a,part)
    constructor <;> linarith
  calc
    _ ≤ |coordinates t (activeSlot a,part) - (center a part : ℝ)| +
      |(center a part : ℝ) - (if part then (target a).im else (target a).re)| :=
        abs_sub_le _ _ _
    _ ≤ _ := add_le_add hmid (center_accurate a part)

/-- Every accepted box excludes the complete original reduced feasibility predicate. -/
theorem rejectCanonical_sound (b : Box Coordinate) (u : Unit) (t : Reduced)
    (hc : rejectCanonical b u = true) (hb : b.Contains (coordinates t)) : ¬ Feasible t := by
  cases u
  have hn (a : ActiveSlot) :
      ‖value t (activeSlot a) - target a‖ ≤ (retainedTolerance : ℝ) := by
    have hr := checked_component_bound b t hc hb a false
    have hi := checked_component_bound b t hc hb a true
    simp only [active_value, Bool.false_eq_true, if_false, if_true] at hr hi
    calc
      _ ≤ |(value t (activeSlot a) - target a).re| +
          |(value t (activeSlot a) - target a).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ ((halfWidth : ℝ) + (centerError : ℝ)) +
          ((halfWidth : ℝ) + (centerError : ℝ)) := by
            simpa only [Complex.sub_re, Complex.sub_im] using add_le_add hr hi
      _ ≤ _ := by norm_num [halfWidth, centerError, retainedTolerance]
  exact no_feasible_near_targets t (fun i j => hn (.inl (i,j)))
    (fun i j => hn (.inr (i,j)))

/-- A nonempty rational cylinder: only P,Y are narrowed; all Z coordinates stay [-1,1]. -/
def cylinder : Box Coordinate where
  lower p := match p.1 with
    | .inl a => max (-1) (center (.inl a) p.2 - halfWidth)
    | .inr (.inl a) => max (-1) (center (.inr a) p.2 - halfWidth)
    | .inr (.inr _) => -1
  upper p := match p.1 with
    | .inl a => min 1 (center (.inl a) p.2 + halfWidth)
    | .inr (.inl a) => min 1 (center (.inr a) p.2 + halfWidth)
    | .inr (.inr _) => 1

/-- Actual acceptance, with no externally asserted checker-success hypothesis. -/
theorem cylinder_accepts : rejectCanonical cylinder () = true := by
  apply decide_eq_true
  intro a part
  cases a <;> exact ⟨le_max_right _ _, min_le_right _ _⟩

/-- Every point in the certified cylinder also lies in the original root. -/
theorem cylinder_subset_root (x : Coordinate → ℝ) (hx : cylinder.Contains x) :
    root.Contains x := by
  have hl (p : Coordinate) : (-1 : ℚ) ≤ cylinder.lower p := by
    rcases p with ⟨a | (a | a),part⟩
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact le_refl _
  have hu (p : Coordinate) : cylinder.upper p ≤ (1 : ℚ) := by
    rcases p with ⟨a | (a | a),part⟩
    · exact min_le_left _ _
    · exact min_le_left _ _
    · exact le_refl _
  intro p
  have hlr : (-1 : ℝ) ≤ (cylinder.lower p : ℝ) := by exact_mod_cast hl p
  have hur : (cylinder.upper p : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hu p
  simpa [root] using And.intro (hlr.trans (hx p).1) ((hx p).2.trans hur)

/-- A rational center in every restricted coordinate and zero in every free coordinate. -/
def centerPoint (p : Coordinate) : ℝ := match p.1 with
  | .inl a => (center (.inl a) p.2 : ℝ)
  | .inr (.inl a) => (center (.inr a) p.2 : ℝ)
  | .inr (.inr _) => 0

theorem centerPoint_mem : cylinder.Contains centerPoint := by
  intro ⟨s,part⟩
  have hwidth : (0 : ℝ) ≤ (halfWidth : ℝ) := by norm_num [halfWidth]
  have hcenter (a : ActiveSlot) :
      ((max (-1) (center a part - halfWidth) : ℚ) : ℝ) ≤ (center a part : ℝ) ∧
      (center a part : ℝ) ≤ ((min 1 (center a part + halfWidth) : ℚ) : ℝ) := by
    have hs := center_in_unit_interval a part
    have hl : (-1 : ℝ) ≤ (center a part : ℝ) := by exact_mod_cast hs.1
    have hu : (center a part : ℝ) ≤ 1 := by exact_mod_cast hs.2
    push_cast
    exact ⟨max_le hl (by linarith), le_min hu (by linarith)⟩
  rcases s with a | (a | a)
  · exact hcenter (.inl a)
  · exact hcenter (.inr a)
  · norm_num [cylinder, centerPoint]

/-- Actual accepted leaf, separately from the root's still-open proof obligation. -/
theorem cylinder_certificate_accepts :
    check rejectCanonical cylinder (.leaf ()) = true := cylinder_accepts

theorem cylinder_excludes (t : Reduced) (ht : cylinder.Contains (coordinates t)) :
    ¬ Feasible t := rejectCanonical_sound cylinder () t cylinder_accepts ht

/-- The new rule does not pretend that its small cylinder covers the whole search root. -/
theorem root_not_accepted : rejectCanonical root () = false := by
  cases h : rejectCanonical root () with
  | false => rfl
  | true =>
    have hc := (of_decide_eq_true h) (Sum.inl (0,0)) false
    have he : center (.inl (0,0)) false = (-1/2 : ℚ) := by rfl
    have hh : (-1/2 : ℚ) - halfWidth ≤ -1 := by
      simpa only [he, root] using hc.1
    norm_num [halfWidth] at hh

/-- No coordinate interval of this actual certificate is a singleton or empty. -/
theorem cylinder_positive_width (p : Coordinate) : cylinder.lower p < cylinder.upper p := by
  have hw : (0 : ℚ) < halfWidth := by norm_num [halfWidth]
  have hc (a : ActiveSlot) (part : Bool) :
      max (-1) (center a part-halfWidth) < min 1 (center a part+halfWidth) := by
    obtain ⟨hl,hu⟩ := center_in_unit_interval a part
    rw [max_lt_iff]
    constructor <;> rw [lt_min_iff] <;> constructor <;> linarith
  rcases p with ⟨s,part⟩
  rcases s with a | (a | a)
  · exact hc (.inl a) part
  · exact hc (.inr a) part
  · norm_num [cylinder]

/-- Future whole-root certificates may use this sound leaf; none is assumed to exist. -/
theorem not_fourBasesExist_of_canonical_certificate
    (c : Certificate Coordinate Unit) (hc : check rejectCanonical root c = true) :
    ¬ FourBasesExist :=
  not_fourBasesExist_of_certificate rejectCanonical rejectCanonical_sound c hc

end QuantumAlgorithm.MUBReducedCover.Canonical
