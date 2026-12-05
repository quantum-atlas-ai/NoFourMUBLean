import MUB6Joint.Mixed.FourPlaced
import KernelAtlas.X.SC175.PilotSlabBars
import KernelAtlas.X.SC175.StageC2
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6 QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Use the actual released global Stage C graph and phase tree on any originally represented SC175 perturbation. -/
theorem quartet_excluded (s : Witness) (h : Placed s) (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ)
    (hw : wnorm w ≤ s.radius) (hn : frob (Q-center s-tang (dirs s) w-wind N) ≤ s.normal) : ¬ QuartetEdge (phaseMat Q) := by
  obtain ⟨Δ,eqv,ad⟩ := h Q N w hw hn
  let C := stageC2 (Rat.cast_nonneg.mpr (by decide +kernel)) PilotSlabs.source_op le_rfl le_rfl le_rfl le_rfl le_rfl
  exact fun quartet => C.excludes ad (quartetEdge_of_equivalent eqv quartet)

/-- The four original affine enclosures exclude a quartet at every represented matrix. -/
theorem four_exclude (i : Fin 4) :
    let s := (Group00.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ s.radius →
      frob (Q-center s-tang (dirs s) w-wind N) ≤ s.normal → ¬ QuartetEdge (phaseMat Q) :=
  quartet_excluded _ (original_four i)

#print axioms four_exclude
run_cmd do
  for ax in ← Lean.collectAxioms ``four_exclude do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.SourceTube
