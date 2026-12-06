import MUB6Joint.Mixed.RoundedT0Audit.Shard000
import MUB6Joint.Mixed.RoundedT0Audit.Shard008
import MUB6Joint.Mixed.RoundedT0Audit.Shard016
import MUB6Joint.Mixed.RoundedT0Audit.Shard024
import MUB6Joint.Mixed.RoundedT0Audit.Shard032
import MUB6Joint.Mixed.RoundedT0Audit.Shard040
import MUB6Joint.Mixed.RoundedT0Audit.Shard048
import MUB6Joint.Mixed.RoundedT0Audit.Shard056
import MUB6Joint.Mixed.RoundedT0Audit.Shard064
import MUB6Joint.Mixed.RoundedT0Audit.Shard072
import MUB6Joint.Mixed.RoundedT0Audit.Shard080
import MUB6Joint.Mixed.SelectedTargets.Core
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace MUB6Joint.MixedFourier.AffineCaps.RoundedT0Winding.Original
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
def rows87 : Fin 87 → VerifiedOriginal := ![Shard000.verified 0, Shard000.verified 1, Shard000.verified 2, Shard000.verified 3, Shard000.verified 4, Shard000.verified 5, Shard000.verified 6, Shard000.verified 7, Shard008.verified 0, Shard008.verified 1, Shard008.verified 2, Shard008.verified 3, Shard008.verified 4, Shard008.verified 5, Shard008.verified 6, Shard008.verified 7, Shard016.verified 0, Shard016.verified 1, Shard016.verified 2, Shard016.verified 3, Shard016.verified 4, Shard016.verified 5, Shard016.verified 6, Shard016.verified 7, Shard024.verified 0, Shard024.verified 1, Shard024.verified 2, Shard024.verified 3, Shard024.verified 4, Shard024.verified 5, Shard024.verified 6, Shard024.verified 7, Shard032.verified 0, Shard032.verified 1, Shard032.verified 2, Shard032.verified 3, Shard032.verified 4, Shard032.verified 5, Shard032.verified 6, Shard032.verified 7, Shard040.verified 0, Shard040.verified 1, Shard040.verified 2, Shard040.verified 3, Shard040.verified 4, Shard040.verified 5, Shard040.verified 6, Shard040.verified 7, Shard048.verified 0, Shard048.verified 1, Shard048.verified 2, Shard048.verified 3, Shard048.verified 4, Shard048.verified 5, Shard048.verified 6, Shard048.verified 7, Shard056.verified 0, Shard056.verified 1, Shard056.verified 2, Shard056.verified 3, Shard056.verified 4, Shard056.verified 5, Shard056.verified 6, Shard056.verified 7, Shard064.verified 0, Shard064.verified 1, Shard064.verified 2, Shard064.verified 3, Shard064.verified 4, Shard064.verified 5, Shard064.verified 6, Shard064.verified 7, Shard072.verified 0, Shard072.verified 1, Shard072.verified 2, Shard072.verified 3, Shard072.verified 4, Shard072.verified 5, Shard072.verified 6, Shard072.verified 7, Shard080.verified 0, Shard080.verified 1, Shard080.verified 2, Shard080.verified 3, Shard080.verified 4, Shard080.verified 5, Shard080.verified 6]
theorem original_locators_unique :
    ((List.finRange 87).map (fun i => ((rows87 i).p.seed,(rows87 i).p.capIndex))).Nodup := by decide +kernel
theorem original_transfer (i : Fin 87) {σ ιr ιe : Type} (S : σ → Mixed.SeedBallCert)
    (A : ιr → RecordCert) (E : ιe → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (ids : σ → Nat) (j l : σ) (hs : ids j = (rows87 i).p.seed) (ht : ids l = (rows87 i).p.target)
    (cs : ChartMatches (S j) (rows87 i).p.sourceChart) (ct : ChartMatches (S l) (rows87 i).p.targetChart)
    (w : Fin 4 → ℝ) (sphere : wnorm w = (S j).r) (hit : (rows87 i).p.cap.Hits (S j).r w) :
    SeedTargetEHolds S A E j (.seed (.t0 l (rows87 i).p.winding)) w :=
  (rows87 i).bound.semantic (rows87 i).geom (rows87 i).valid S A E ids j l hs ht cs ct w sphere hit
theorem retained (i : Fin 87) : (rows87 i).p.seed < 2775 ∧ (rows87 i).p.seed ∉ Mixed.Selected.omitted ∧
    (rows87 i).p.target < 2775 ∧ (rows87 i).p.target ∉ Mixed.Selected.omitted := by
  exact (by decide +kernel : ∀ i : Fin 87, (rows87 i).p.seed < 2775 ∧ (rows87 i).p.seed ∉ Mixed.Selected.omitted ∧ (rows87 i).p.target < 2775 ∧ (rows87 i).p.target ∉ Mixed.Selected.omitted) i
def sourceId (i : Fin 87) : Mixed.Selected.Id := ⟨⟨(rows87 i).p.seed, (retained i).1⟩,(retained i).2.1⟩
def targetId (i : Fin 87) : Mixed.Selected.Id := ⟨⟨(rows87 i).p.target,(retained i).2.2.1⟩,(retained i).2.2.2⟩
theorem selected_transfer (i : Fin 87) {ιr ιe : Type} (S : Mixed.Selected.Id → Mixed.SeedBallCert)
    (A : ιr → RecordCert) (E : ιe → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (cs : ChartMatches (S (sourceId i)) (rows87 i).p.sourceChart)
    (ct : ChartMatches (S (targetId i)) (rows87 i).p.targetChart)
    (w : Fin 4 → ℝ) (sphere : wnorm w = (S (sourceId i)).r)
    (hit : (rows87 i).p.cap.Hits (S (sourceId i)).r w) :
    SeedTargetEHolds S A E (sourceId i) (.seed (.t0 (targetId i) (rows87 i).p.winding)) w :=
  original_transfer i S A E (fun j => j.val.val) (sourceId i) (targetId i) rfl rfl cs ct w sphere hit
#print axioms original_transfer
#print axioms selected_transfer
run_cmd do
  for n in [``original_locators_unique, ``original_transfer, ``retained, ``selected_transfer] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.AffineCaps.RoundedT0Winding.Original
