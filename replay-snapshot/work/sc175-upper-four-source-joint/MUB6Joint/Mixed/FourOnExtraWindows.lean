import MUB6Joint.Mixed.FourPlacedWindow
import SC175Consumer.RecoveredBarsExtras
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The same representative of each Group00 input serves in both newly
checked windows at the original normalized radius. -/
theorem four_on_extra (i : Fin 4) :
    let s := (Group00.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ),
      wnorm w ≤ (s.radius : ℝ) → frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ) →
      ∃ Δ : RMat6, Equivalent (phaseMat Q) (E ((1 / (2 * Real.pi)) • Pmat tab.pq + Δ)) ∧
        ∀ k : Fin AuditCover.Extra.recovered.length, OnWindow Δ (AuditCover.Extra.recovered.get k) := by
  dsimp only
  intro Q N w hw hn
  obtain ⟨Δ, equivalent, all⟩ := four_on_windows i Q N w hw hn
  exact ⟨Δ, equivalent, fun k => all (AuditCover.Extra.recovered.get k)⟩

#print axioms four_on_extra
run_cmd do
  for ax in ← Lean.collectAxioms ``four_on_extra do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube
