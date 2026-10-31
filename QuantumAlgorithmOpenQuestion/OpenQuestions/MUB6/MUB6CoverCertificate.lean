import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6Model
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6BoxExclusion
import QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.RationalBoxCover.RationalBoxCover
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-!
# Rational cover certificates for the unrestricted MUB6 matrix model

All 216 real matrix coordinates are retained. The root contains every exact
unbiased triple. An accepted exhaustive tree would refute FourBasesExist;
no such global certificate is constructed or assumed to exist here.
The entry-only leaf rule is a preliminary rule, not a complete MUB solver.
-/

namespace QuantumAlgorithm.MUBCover



abbrev Entry := Fin 3 × (Fin 6 × Fin 6)
abbrev Coordinate := Entry × Bool

structure Triple where
  U : Matrix (Fin 6) (Fin 6) ℂ
  V : Matrix (Fin 6) (Fin 6) ℂ
  W : Matrix (Fin 6) (Fin 6) ℂ

def Feasible (t : Triple) : Prop := MUB.IsUnbiasedTriple t.U t.V t.W

noncomputable def entry (t : Triple) (e : Entry) : ℂ :=
  (if e.1 = 0 then t.U else if e.1 = 1 then t.V else t.W) e.2.1 e.2.2

/-- false selects the real coordinate, true the imaginary coordinate. -/
noncomputable def coordinates (t : Triple) (p : Coordinate) : ℝ :=
  if p.2 then (entry t p.1).im else (entry t p.1).re

def root : Box Coordinate := ⟨fun _ => -1 / 2, fun _ => 1 / 2⟩

/-- The original exact matrix predicate, not a grid-restricted surrogate. -/
theorem entry_normSq (t : Triple) (ht : Feasible t) (e : Entry) :
    Complex.normSq (entry t e) = (1 : ℝ) / 6 := by
  rcases ht with ⟨_, _, _, hu, hv, hw, _, _, _⟩
  rcases e with ⟨r, i, j⟩
  fin_cases r
  · simpa [entry] using hu i j
  · simpa [entry] using hv i j
  · simpa [entry] using hw i j

/-- Exact rational component bounds; no approximation of sqrt(1/6). -/
theorem components_le_half (z : ℂ) (hz : Complex.normSq z = (1 : ℝ) / 6) :
    |z.re| ≤ (1 : ℝ) / 2 ∧ |z.im| ≤ (1 : ℝ) / 2 := by
  rw [Complex.normSq_apply] at hz
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- All unrestricted feasible triples are covered by this fixed rational root. -/
theorem root_contains (t : Triple) (ht : Feasible t) :
    root.Contains (coordinates t) := by
  intro ⟨e, part⟩
  obtain ⟨hr, hi⟩ := components_le_half (entry t e) (entry_normSq t ht e)
  cases part
  · simpa [root, coordinates, neg_div] using (abs_le.mp hr)
  · simpa [root, coordinates, neg_div] using (abs_le.mp hi)

def center (b : Box Coordinate) (p : Coordinate) : ℚ :=
  (b.lower p + b.upper p) / 2

def radius (b : Box Coordinate) (p : Coordinate) : ℚ :=
  (b.upper p - b.lower p) / 2

/-- One preliminary leaf rule, using exact component envelopes of one entry. -/
def rejectEntry (b : Box Coordinate) (e : Entry) : Bool :=
  ComplexBox.rejectsUnbiased6TranslatedEither
    (center b (e, false)) (center b (e, true))
    (radius b (e, false)) (radius b (e, true))

/-- Endpoint membership supplies actual bounds, not unverified numeric metadata. -/
theorem rejectEntry_sound (b : Box Coordinate) (e : Entry) (t : Triple)
    (hcheck : rejectEntry b e = true) (ht : b.Contains (coordinates t)) :
    ¬ Feasible t := by
  intro hf
  have hr := midpoint_bound (b.lower (e, false)) (b.upper (e, false))
    (coordinates t (e, false)) (ht (e, false)).1 (ht (e, false)).2
  have hi := midpoint_bound (b.lower (e, true)) (b.upper (e, true))
    (coordinates t (e, true)) (ht (e, true)).1 (ht (e, true)).2
  exact (ComplexBox.rejectsUnbiased6TranslatedEither_sound hcheck
    (entry t e) hr hi) (entry_normSq t hf e)

/-- Extensible end-to-end interface: only a genuinely accepted complete root
    certificate, with a proved local rule, implies the original nonexistence claim.
    The certificate is an input, not an existence assertion. -/
theorem not_fourBasesExist_of_certificate {ω : Type*}
    (reject : Box Coordinate → ω → Bool)
    (local_sound : ∀ b w t, reject b w = true →
      b.Contains (coordinates t) → ¬ Feasible t)
    (c : Certificate Coordinate ω) (hc : check reject root c = true) :
    ¬ MUB.FourBasesExist := by
  intro hfour
  obtain ⟨U, V, W, htriple⟩ := MUB.fourBasesExist_iff_unbiasedTriple.mp hfour
  let t : Triple := ⟨U, V, W⟩
  have ht : Feasible t := htriple
  exact check_sound coordinates Feasible reject local_sound c root hc t
    (root_contains t ht) ht

/-- Concrete soundness consumer for the preliminary entry-only rule.
    This does not supply, or promise the existence of, an accepting certificate. -/
theorem not_fourBasesExist_of_entry_certificate
    (c : Certificate Coordinate Entry) (hc : check rejectEntry root c = true) :
    ¬ MUB.FourBasesExist :=
  not_fourBasesExist_of_certificate rejectEntry rejectEntry_sound c hc

end QuantumAlgorithm.MUBCover
