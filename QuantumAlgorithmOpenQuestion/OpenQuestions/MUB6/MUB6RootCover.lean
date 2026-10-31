import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6RationalKrawczyk
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

/-! Finite closed-box coverage with zero-preserving contractions and no skipped branches. -/
namespace QuantumAlgorithm.MUB6Root


def intersect {n : ℕ} (a b : Box (Fin n)) : Box (Fin n) :=
  ⟨fun i => max (a.lower i) (b.lower i),fun i => min (a.upper i) (b.upper i)⟩

theorem mem_intersect {n : ℕ} (a b : Box (Fin n)) (x : Vec n)
    (ha : a.Contains x) (hb : b.Contains x) : (intersect a b).Contains x := by
  intro i
  simpa [intersect] using And.intro (max_le (ha i).1 (hb i).1) (le_min (ha i).2 (hb i).2)

inductive CoverTree (n k : ℕ) where
  | unresolved : CoverTree n k
  | empty : CoverTree n k
  | destination : Fin k → CoverTree n k
  | split : Fin n → ℚ → CoverTree n k → CoverTree n k → CoverTree n k
  | contract : Witness n → CoverTree n k → CoverTree n k

def coverCheck {n k : ℕ} (target : Fin k → Box (Fin n))
    (boundsCheck : Box (Fin n) → Witness n → Bool)
    (b : Box (Fin n)) (c : CoverTree n k) : Bool := match c with
  | .unresolved => false
  | .empty => decide (∃ i, b.upper i < b.lower i)
  | .destination a => decide (∀ i, (target a).lower i ≤ b.lower i ∧ b.upper i ≤ (target a).upper i)
  | .split i cut l r => decide (b.lower i ≤ cut ∧ cut ≤ b.upper i) &&
      coverCheck target boundsCheck (b.left i cut) l && coverCheck target boundsCheck (b.right i cut) r
  | .contract w child => decide (valid b w) && boundsCheck b w &&
      coverCheck target boundsCheck (intersect b (imageBox b w)) child
termination_by structural c

/-- A checked finite tree covers ALL zeros by the declared target boxes. -/
theorem coverCheck_sound {n k : ℕ} (F : Vec n → Vec n) (J : Vec n → Mat n)
    (hd : AlongDerivative F J) (target : Fin k → Box (Fin n))
    (boundsCheck : Box (Fin n) → Witness n → Bool)
    (hsound : ∀ b w, boundsCheck b w=true → Bounds F J b w)
    (c : CoverTree n k) (b : Box (Fin n)) (hc : coverCheck target boundsCheck b c=true)
    (x : Vec n) (hx : b.Contains x) (hz : F x=0) : ∃ a, (target a).Contains x := by
  induction c generalizing b with
  | unresolved => simp [coverCheck] at hc
  | empty =>
    have he := of_decide_eq_true hc
    obtain ⟨i,hi⟩ := he
    have hh := hx i
    have hi' : (b.upper i : ℝ) < (b.lower i : ℝ) := by exact_mod_cast hi
    linarith [hh.1,hh.2]
  | destination a =>
    refine ⟨a,fun i => ?_⟩
    have hb := (of_decide_eq_true hc) i
    have hl : ((target a).lower i : ℝ) ≤ (b.lower i : ℝ) := by exact_mod_cast hb.1
    have hu : (b.upper i : ℝ) ≤ ((target a).upper i : ℝ) := by exact_mod_cast hb.2
    exact ⟨hl.trans (hx i).1,(hx i).2.trans hu⟩
  | split i cut l r ihl ihr =>
    simp only [coverCheck,Bool.and_eq_true] at hc
    rcases contains_left_or_right b x hx i cut with hl | hr
    · exact ihl (b.left i cut) hc.1.2 hl
    · exact ihr (b.right i cut) hc.2 hr
  | contract w child ih =>
    simp only [coverCheck,Bool.and_eq_true] at hc
    have hi := image_contains_zero F J hd b w (of_decide_eq_true hc.1.1)
      (hsound b w hc.1.2) x hx hz
    exact ih (intersect b (imageBox b w)) hc.2 (mem_intersect b (imageBox b w) x hx hi)
end QuantumAlgorithm.MUB6Root
