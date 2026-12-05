import MUB6Joint.Mixed.FourPlacedWindow
import SC175Consumer.RecoveredBars111
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Use one representative of the input in each original affine enclosure to
classify all normalized rays in the 111 checked SC175 windows. -/
theorem four_on_111 (i : Fin 4) :
    let s := (Group00.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ),
      wnorm w ≤ (s.radius : ℝ) → frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ) →
      ∃ Δ : RMat6, Equivalent (phaseMat Q) (E ((1 / (2 * Real.pi)) • Pmat tab.pq + Δ)) ∧
        ∀ (k : Fin AuditCover.Extended111.recovered.length) (β : I6 → ℝ), β j0 = 0 →
          |β m1 - (L1.get (AuditCover.Extended111.recovered.get k).first).k / 192| ≤ 2 ^ 3 / 192 →
          |β m2 - (L2.get (AuditCover.Extended111.recovered.get k).second).k / 192| ≤ 2 ^ 3 / 192 →
          (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
          ∃ (u : I6 → ℝ) (a : ℝ), u j0 = 0 ∧ 0 ≤ a ∧ (∀ j, |β j - u j| ≤ a) ∧
            (LeafRej ((1 / (2 * Real.pi)) • Pmat tab.pq) Δ u a ∨ ∃ L ∈ labs2,
              ∀ x : I6 → ℝ, ∑ j, x j = 0 → ∑ j, x j ^ 2 ≤ 29 / 6 * a ^ 2 →
                InLabel L.v L.s (fun j => e (u j + x j))) := by
  dsimp only
  intro Q N w hw hn
  obtain ⟨Δ, equivalent, all⟩ := four_on_windows i Q N w hw hn
  exact ⟨Δ, equivalent, fun k => all (AuditCover.Extended111.recovered.get k)⟩

#print axioms four_on_111
run_cmd do
  for ax in ← Lean.collectAxioms ``four_on_111 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube
