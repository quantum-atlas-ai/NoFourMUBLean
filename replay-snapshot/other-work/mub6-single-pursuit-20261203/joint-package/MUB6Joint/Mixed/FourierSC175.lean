import MUB6Joint.Mixed.FourierChecked
import NoFourMUBs.X.Radius0175
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The published SC175 exclusion in the phase coordinates of the mixed atlas. -/
theorem sc175 : XExclusion (7/40) := by
  intro δ horizontal small had
  rw [← canonical_phases] at had ⊢
  exact X.core0175 δ horizontal (small.trans X.rho0175_lt.le) had

/-- No Hadamard representative in a checked enclosure is a quartet edge. -/
theorem excludes (s : Witness) (h : s.check = true)
    (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ)
    (hw : wnorm w ≤ (s.radius : ℝ))
    (hn : frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ))
    (had : Hadamard6.IsHadamard (phaseMat Q)) : ¬ QuartetEdge (phaseMat Q) := by
  obtain ⟨Z, M, link, close⟩ := checked_near s h Q N w hw hn
  exact fun edge => X.no_quartet_near_F6_r0175_phase Z M close
    (isHadamard_of_equivalent link had) (quartetEdge_of_equivalent link edge)

run_cmd do
  for decl in #[``sc175, ``excludes] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier
