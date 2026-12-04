import MUB6Joint.Mixed.SourceTube
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group00
import KernelAtlas.X.SC175.DirectTube
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6 QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- All matrices in a given source enclosure have an equivalent representative in the original SC175 admissible set. -/
def Placed (s : Witness) : Prop :=
  ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ (s.radius:ℝ) →
    frob (Q-center s-tang (dirs s) w-wind N) ≤ (s.normal:ℝ) →
    ∃ Δ : RMat6, Equivalent (phaseMat Q) (E ((1/(2*Real.pi)) • Pmat tab.pq + Δ)) ∧
      Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar Δ

/-- Interpret a closed source fit at the exact four SC175 radii (rational bars in cycles). -/
theorem placed_of_fit (s : Witness) (f : FourierTube.Fit) (orig : s.check = true) (ok : FourierTube.checks s f = true) : Placed s := by
  intro Q N w hw hn
  obtain ⟨δ,hor,eqv,near,plane⟩ := fitted s f orig ok Q N w hw hn
  obtain ⟨Δ,link,ad⟩ := DirectTube.at_tangent hor near plane
  exact ⟨Δ,equivalent_trans eqv link,ad⟩

private def pilotFit : Fin 4 → FourierTube.Fit := ![FourierTube.Group00.fit2346, FourierTube.Group00.fit2569, FourierTube.Group00.fit2598, FourierTube.Group00.fit2634]

/-- Every phase in any of the four original Group00 affine enclosures satisfies the SC175 admissibility conditions up to equivalence. -/
theorem original_four (i : Fin 4) : Placed (Group00.records.get i).2.val := by
  apply placed_of_fit _ (pilotFit i) (Group00.records.get i).2.property
  fin_cases i
  · exact FourierTube.Group00.valid2346
  · exact FourierTube.Group00.valid2569
  · exact FourierTube.Group00.valid2598
  · exact FourierTube.Group00.valid2634

#print axioms original_four
run_cmd do
  for ax in ← Lean.collectAxioms ``original_four do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.SourceTube
