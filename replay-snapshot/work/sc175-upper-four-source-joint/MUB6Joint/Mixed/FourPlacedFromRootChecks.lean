import MUB6Joint.Mixed.FourPlacedFromCover
import SC175Consumer.CoverFromAuditedParams
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The four published source balls exclude quartets when the original phase-tree root checks hold. -/
theorem four_exclude_of_roots
    (root_checks : ∀ c₁ ∈ L1, ∀ c₂ ∈ L2,
      ∃ hs, subL cfg t2cfg (leafLH labs2 labT2 408) c₁ c₂ L3 L4 L5 hs = true)
    (i : Fin 4) :
    let s := (Group00.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ s.radius →
      frob (Q-center s-tang (dirs s) w-wind N) ≤ s.normal → ¬ QuartetEdge (phaseMat Q) :=
  four_exclude_from_cover AuditCover.parameter_check (AuditCover.covered_at_bars root_checks) i

#print axioms four_exclude_of_roots
run_cmd do
  for ax in ← Lean.collectAxioms ``four_exclude_of_roots do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube
