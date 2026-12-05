import MUB6Joint.Mixed.FourPlaced
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Transfer quartet exclusion from the original admissible SC175 region to
a source ellipsoid using its already checked placement and equivalence. -/
theorem exclude_placed (excludes : ∀ Δ : RMat6,
      Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar Δ →
      ¬ QuartetEdge (E ((1 / (2 * Real.pi)) • Pmat tab.pq + Δ)))
    (s : Witness) (place : Placed s) (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ)
    (hw : wnorm w ≤ s.radius) (hn : frob (Q-center s-tang (dirs s) w-wind N) ≤ s.normal) :
    ¬ QuartetEdge (phaseMat Q) := by
  obtain ⟨Δ, eqv, inside⟩ := place Q N w hw hn
  exact fun quartet => excludes Δ inside (quartetEdge_of_equivalent eqv quartet)

#print axioms exclude_placed
run_cmd do
  for ax in ← Lean.collectAxioms ``exclude_placed do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube
