module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0EdgeTransport
import Lean.Util.CollectAxioms

/-! All 741 original seed-0 labels exclude an orthogonal or mutually unbiased
pair inside one label, including different vectors and free global phases.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 5000
namespace QatlibOpenQuestions.MUB6.Seed0Support
open StageCSupport

private def centre : EdgeWitness := ⟨fun _ => 0, 599/100, 601/100, 1, 2/5⟩

private theorem certified : centre.check = true ∧ centre.rejectsO = true ∧ centre.rejectsU = true := by
  decide +kernel

theorem same_label {l : PhaseLabel} (hr : l.radius ≤ 31/1000)
    (f g : Fin 6 → ℂ) (hf : l.contains f) (hg : l.contains g) :
    (∑ i, star (f i)*g i) ≠ 0 ∧ Complex.normSq (∑ i, star (f i)*g i) ≠ 6 := by
  have axis : centre.connects l l = true := by
    apply decide_eq_true
    constructor
    · intro i
      apply Fin.ext
      simp [centre,phaseIndices]
    · change 2*(314159266/10^8)*(l.radius+l.radius) ≤ (2/5:ℚ)
      linarith only [hr]
  exact ⟨centre.excludes_orthogonal_labels l l certified.1 axis certified.2.1 f g hf hg,
    centre.excludes_unbiased_labels l l certified.1 axis certified.2.2 f g hf hg⟩

theorem actual_same_label (a : Fin 741) (f g : Fin 6 → ℂ)
    (hf : (label a).contains f) (hg : (label a).contains g) :
    (∑ i, star (f i)*g i) ≠ 0 ∧ Complex.normSq (∑ i, star (f i)*g i) ≠ 6 := by
  have allRadii : ∀ b : Fin 741, (label b).radius ≤ 31/1000 := by decide +kernel
  exact same_label (allRadii a) f g hf hg

#print axioms actual_same_label
run_cmd do
  for a in ← Lean.collectAxioms ``actual_same_label do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
