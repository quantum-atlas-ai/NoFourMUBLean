module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCIntegerSupport
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SameLabel
import Lean.Util.CollectAxioms

/-!
# Integral bounds certify actual continuous edges on the seed-0 label table
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support
open StageCSupport

def PairEntry.integer (e : PairEntry) : IntegerEdgeBounds := ⟨e.lower,e.upper,e.gradient,e.timeUp⟩

def PairEntry.integerCheck (e : PairEntry) : Bool :=
  let a := label e.a
  let b := label e.b
  let k := phaseIndices a.center b.center
  let q := e.integer
  decide (e.b.val ≤ e.a.val ∧ q.check k = true ∧
    2*(314159266/10^8)*(a.radius + b.radius) ≤ (q.witness k).angle ∧
    ((orth e.a).testBit e.b.val || q.rejectsO) = true ∧
    ((cross e.a).testBit e.b.val || q.rejectsU) = true ∧
    (orth e.a).testBit e.b.val = (orth e.b).testBit e.a.val ∧
    (cross e.a).testBit e.b.val = (cross e.b).testBit e.a.val)

theorem PairEntry.integer_sound (e : PairEntry) (h : e.integerCheck = true) : e.Physical := by
  obtain ⟨_, numeric, time, ortho, unb, _, _⟩ := of_decide_eq_true h
  let k := phaseIndices (label e.a).center (label e.b).center
  let w := e.integer.witness k
  have check : w.check = true := e.integer.check_sound k numeric
  have connect : w.connects (label e.a) (label e.b) = true := decide_eq_true ⟨fun _ => rfl, time⟩
  intro f g hf hg
  constructor
  · intro absent
    apply w.excludes_orthogonal_labels _ _ check connect _ f g hf hg
    apply e.integer.rejectsO_sound
    simpa only [absent,Bool.false_or] using ortho
  · intro absent
    apply w.excludes_unbiased_labels _ _ check connect _ f g hf hg
    apply e.integer.rejectsU_sound
    simpa only [absent,Bool.false_or] using unb

def PairEntry.reverseLabels (e : PairEntry) : PairEntry := {e with a := e.b, b := e.a}

/-- The source tables are checked in both orders. Conjugate symmetry gives
the physical conclusions in reverse order without another phase-table lookup. -/
theorem PairEntry.both_directions (e : PairEntry) (h : e.integerCheck = true) :
    e.Physical ∧ e.reverseLabels.Physical := by
  obtain ⟨_, _, _, _, _, os, us⟩ := of_decide_eq_true h
  refine ⟨e.integer_sound h, ?_⟩
  intro f g hf hg
  obtain ⟨o,u⟩ := e.integer_sound h g f hg hf
  have reverseSum : (starRingEnd ℂ) (∑ i, star (f i)*g i) = ∑ i, star (g i)*f i := by
    simp only [map_sum, map_mul, Complex.star_def, starRingEnd_self_apply]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  constructor
  · intro absent zero
    apply o (os.trans absent)
    rw [← reverseSum, zero, map_zero]
  · intro absent six
    apply u (us.trans absent)
    rw [← reverseSum, Complex.normSq_conj]
    exact six

/-- Split a packed source witness into four unsigned 32-bit numerators. -/
def fromPacked (a b : Fin 741) (x : Nat) : PairEntry where
  a := a
  b := b
  lower := x % (2^32)
  upper := (x >>> 32) % (2^32)
  gradient := (x >>> 64) % (2^32)
  timeUp := x >>> 96

/-- One strict lower-triangular row supplies the physical implication in both orders. -/
def PhysicalRow (a : Fin 741) : Prop :=
  ∀ b : Fin 741, b.val < a.val → labelsPhysical a b ∧ labelsPhysical b a

theorem all_pairs_of_rows (rows : ∀ a, PhysicalRow a) (a b : Fin 741) : labelsPhysical a b := by
  rcases lt_trichotomy a.val b.val with hab | hab | hab
  · exact (rows b a hab).2
  · have eqn : a = b := Fin.ext hab
    subst b
    intro f g hf hg
    have h := actual_same_label a f g hf hg
    exact ⟨fun _ => h.1, fun _ => h.2⟩
  · exact (rows a b hab).1

/-- Consecutive complete rows in the original order, used to join independent source modules. -/
def RowRange (start len : Nat) : Prop :=
  ∀ j, start ≤ j → j < start+len → PhysicalRow (Fin.ofNat 741 j)

theorem singleton_row (a : Nat) (h : PhysicalRow (Fin.ofNat 741 a)) : RowRange a 1 := by
  intro j hj hk
  have hj' : j = a := by omega
  simpa only [hj'] using h

theorem join_rows (a l r : Nat) (hl : RowRange a l) (hr : RowRange (a+l) r) : RowRange a (l+r) := by
  intro j lower upper
  by_cases h : j < a+l
  · exact hl j lower h
  · exact hr j (by omega) (by omega)

theorem labels_of_complete_range (allRows : RowRange 0 741) (a b : Fin 741) : labelsPhysical a b := by
  apply all_pairs_of_rows _ a b
  intro v
  have h := allRows v.val (Nat.zero_le _) v.isLt
  have hv : Fin.ofNat 741 v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  rwa [hv] at h

#print axioms PairEntry.integer_sound
run_cmd do
  for a in ← Lean.collectAxioms ``PairEntry.both_directions do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
