import KernelAtlas.X.SC175.PairReplay.Layer000
import KernelAtlas.X.SC175.PairReplay.Layer024
import KernelAtlas.X.SC175.PairReplay.Layer048
import KernelAtlas.X.SC175.PairReplay.Layer072
import KernelAtlas.X.SC175.PairReplay.Layer096
import KernelAtlas.X.SC175.PairReplay.Layer120
import KernelAtlas.X.SC175.PairReplay.Layer144
import KernelAtlas.X.SC175.PairReplay.Layer168
import KernelAtlas.X.SC175.PairReplay.Layer192
import KernelAtlas.X.SC175.PairReplay.Layer216
import KernelAtlas.X.SC175.PairReplay.Layer240
import KernelAtlas.X.SC175.PairReplay.Layer264
import KernelAtlas.X.SC175.PairReplay.Layer288
import KernelAtlas.X.SC175.PairReplay.Layer312
import KernelAtlas.X.SC175.PairReplay.Layer336
import KernelAtlas.X.SC175.PairReplay.Layer360
import KernelAtlas.X.SC175.PairReplay.Layer384

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

theorem all_labels : Span 0 408 :=
  (union (union (union (union block0 block24) (union block48 block72)) (union (union block96 block120) (union block144 block168))) (union (union (union block192 block216) (union block240 block264)) (union (union block288 block312) (union block336 (union block360 block384)))))

/-- There exist ordinary finite hint tables whose exact physical edge tests hold on all 408 original rows. -/
theorem physical_tables : ∃ HO HU : List (List Nat), edgesOK2 tab cfg pq t2cfg tq2 labs2 oR2 uR2 HO HU = true := by
  classical
  have len : labs2.length = 408 := by decide +kernel
  let row (i : Nat) (h : i < 408) := Classical.choice (all_labels i (Nat.zero_le _) h)
  let o (i : Nat) := if h : i < 408 then (row i h).o else fun _ => 0
  let u (i : Nat) := if h : i < 408 then (row i h).u else fun _ => 0
  refine ⟨_, _, checked_edges o u ?_⟩
  intro i hi
  rw [len] at hi ⊢
  simpa only [o,u,dif_pos hi,tests] using (row i hi).valid

#print axioms physical_tables
run_cmd do
  for ax in ← Lean.collectAxioms ``physical_tables do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
