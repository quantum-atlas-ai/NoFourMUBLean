import MUB6Joint.Mixed.FourPlacedFromRootChecks
import SC175Consumer.StageFromAllRoots
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The checked Stage C graph excludes a quartet on any represented SC175 perturbation. -/
theorem quartet_excluded (s : Witness) (h : Placed s) (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ)
    (hw : wnorm w ≤ s.radius) (hn : frob (Q-center s-tang (dirs s) w-wind N) ≤ s.normal) :
    ¬ QuartetEdge (phaseMat Q) := by
  obtain ⟨Δ,eqv,ad⟩ := h Q N w hw hn
  exact fun quartet => UpperPairs.checked_stage.excludes ad (quartetEdge_of_equivalent eqv quartet)

/-- The four original affine balls exclude every quartet through the checked
SC175 tree and physical graph on the corresponding equivalent Hadamard. -/
theorem four_exclude (i : Fin 4) :
    let s := (Group00.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ s.radius →
      frob (Q-center s-tang (dirs s) w-wind N) ≤ s.normal → ¬ QuartetEdge (phaseMat Q) :=
  four_exclude_of_roots ReplayRoots.all_roots i

#print axioms four_exclude
run_cmd do
  for ax in ← Lean.collectAxioms ``four_exclude do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube
