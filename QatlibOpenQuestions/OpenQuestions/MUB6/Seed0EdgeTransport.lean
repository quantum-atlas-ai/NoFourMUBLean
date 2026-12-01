module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PhaseLabels
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportGraphData
import Lean.Util.CollectAxioms

/-! Check published seed-0 label indices, the directions of the two graphs and continuous exclusions.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

open StageCSupport

structure PairEntry where
  a : Fin 741
  b : Fin 741
  lower : ℕ
  upper : ℕ
  gradient : ℕ
  timeUp : ℕ

def PairEntry.witness (e : PairEntry) : EdgeWitness :=
  ⟨phaseIndices (label e.a).center (label e.b).center, (e.lower:ℚ)/10^8, (e.upper:ℚ)/10^8,
    (e.gradient:ℚ)/10^8, (e.timeUp:ℚ)/10^8⟩

def PairEntry.check (e : PairEntry) : Bool :=
  decide (e.b.val < e.a.val ∧ e.witness.check = true ∧ e.witness.connects (label e.a) (label e.b) = true ∧
    e.witness.rejectsO = !((orth e.a).testBit e.b.val) ∧
    e.witness.rejectsU = !((cross e.a).testBit e.b.val))

def labelsPhysical (a b : Fin 741) : Prop :=
  ∀ f g : Fin 6 → ℂ, (label a).contains f → (label b).contains g →
    ((orth a).testBit b.val = false → (∑ i, star (f i)*g i) ≠ 0) ∧
    ((cross a).testBit b.val = false → Complex.normSq (∑ i, star (f i)*g i) ≠ 6)

def PairEntry.Physical (e : PairEntry) : Prop := labelsPhysical e.a e.b

theorem PairEntry.sound (e : PairEntry) (h : e.check = true) : e.Physical := by
  obtain ⟨_,num,align,oo,uu⟩ := of_decide_eq_true h
  intro f g hf hg
  constructor
  · intro absent
    apply e.witness.excludes_orthogonal_labels _ _ num align _ f g hf hg
    simpa only [absent, Bool.not_false] using oo
  · intro absent
    apply e.witness.excludes_unbiased_labels _ _ num align _ f g hf hg
    simpa only [absent, Bool.not_false] using uu

end QatlibOpenQuestions.MUB6.Seed0Support
