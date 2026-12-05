import MUB6Joint.Mixed.FourPlaced
import SC175Consumer.WindowAtPublished
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Classification of each normalized ray in a checked original root window. -/
def OnWindow (Δ : RMat6) (cell : ReplayWindows.Window) : Prop :=
  ∀ (β : I6 → ℝ), β j0 = 0 →
    |β m1 - (L1.get cell.first).k / 192| ≤ 2 ^ 3 / 192 →
    |β m2 - (L2.get cell.second).k / 192| ≤ 2 ^ 3 / 192 →
    (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
    ∃ (u : I6 → ℝ) (a : ℝ), u j0 = 0 ∧ 0 ≤ a ∧ (∀ j, |β j - u j| ≤ a) ∧
      (LeafRej ((1 / (2 * Real.pi)) • Pmat tab.pq) Δ u a ∨ ∃ L ∈ labs2,
        ∀ x : I6 → ℝ, ∑ j, x j = 0 → ∑ j, x j ^ 2 ≤ 29 / 6 * a ^ 2 →
          InLabel L.v L.s (fun j => e (u j + x j)))

/-- One representative from each of the four published enclosures serves in
every checked original root window at the published SC175 radii. -/
theorem four_on_windows (i : Fin 4) :
    let s := (Group00.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ),
      wnorm w ≤ (s.radius : ℝ) → frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ) →
      ∃ Δ : RMat6, Equivalent (phaseMat Q) (E ((1 / (2 * Real.pi)) • Pmat tab.pq + Δ)) ∧
        ∀ cell : ReplayWindows.Window, OnWindow Δ cell := by
  dsimp only
  intro Q N w hw hn
  obtain ⟨Δ, he, ha⟩ := original_four i Q N w hw hn
  refine ⟨Δ, he, ?_⟩
  intro cell β zero h1 h2 cube
  obtain ⟨u, a, hu, ha0, hit, choice⟩ := AuditCover.window_at_bars cell β zero h1 h2 cube
  refine ⟨u, a, hu, ha0, hit, ?_⟩
  rcases choice with rejected | ⟨t1, t2, t3, t4, t5, rfl, rfl, leaf⟩
  · exact Or.inl (rejected Δ ha)
  · obtain ⟨label, mem, hx⟩ := leafL_sound labs2OK leaf
    exact Or.inr ⟨label, mem, fun x hX hN => hx x hX hN⟩

#print axioms four_on_windows
run_cmd do
  for ax in ← Lean.collectAxioms ``four_on_windows do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube
