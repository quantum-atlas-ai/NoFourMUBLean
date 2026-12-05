"""Use the checked first-cap boundary witness in the mixed maximum theorem."""
import json
from pathlib import Path
from time import sleep

from continue_proofs_dec03 import build, t
from extend_four_sc175_with_audited_window_dec05 import exact_import, output, verified

project = t / "sc175-upper-four-source-joint-70cd56c9"
provider = Path("MUB6Joint/SideSigns/Cap2346Boundary")
consumer = Path("MUB6Joint/Mixed/Group00Cap1Maximum")
module = ".".join(consumer.parts)

source = """import MUB6Joint.SideSigns.Cap2346Boundary
import MUB6Joint.Mixed.Group00CapTransfers
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.Pilot

open Matrix Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.Step2Topology NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.FourierSeedReuse QatlibDev.OpenQuestions.MUB6
open MUB6Joint.MixedFourier.ChartRows.Group08 (row2711)
open MUB6Joint.PilotBox
open MUB6Joint.SideSigns.Cap2346Sides

/-- The original row-2346 cap at slot 1 has the native T1 target at row 2711. -/
noncomputable def targets_with_cap1
    (others : (i : Fin 4) → Fin (PilotCaps.published i).1 → SeedTargetE (Fin 2775) Empty (Fin 1))
    (i : Fin 4) (k : Fin (PilotCaps.published i).1) :
    SeedTargetE (Fin 2775) Empty (Fin 1) :=
  if i = 0 ∧ k.val = 1 then .seed (.t1 2711 0 nativeRows nativeCols) else others i k

/-- The global maximum consumer calls the verified transfer at the original cap slot. -/
theorem greatest_with_cap1
    (control : ∀ H : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ i j, (box MUB6Joint.PilotBox.Seed2346.tables (1/2^26) i j).Mem (H i j)) →
      FrobeniusPhysicalBall2346.CenterJets H)
    (x : XExclusion (7/40)) (c1 : ∀ i, MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (edge : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (target_o : (rows x c1 other 2711).o = 1)
    (target_radius : (rows x c1 other 2711).r = (Group08.seed2711.radius : ℝ))
    (target_chart : ∀ v, (rows x c1 other 2711).θ v = (fun i => (row2711.theta i : ℝ)) +
      ((Rat.castHom ℝ).mapMatrix row2711.frame).mulVec v)
    (target : (i : Fin 4) → Fin (PilotCaps.published i).1 → SeedTargetE (Fin 2775) Empty (Fin 1))
    (remaining : ∀ (i : Fin 4) (k : Fin (PilotCaps.published i).1) (w : Fin 4 → ℝ),
      ¬(i = 0 ∧ k.val = 1) →
      ((PilotCaps.published i).2 k).Hits ((Group00.records.get i).2.val.radius : ℝ) w →
      wnorm w = ((Group00.records.get i).2.val.radius : ℝ) →
      SeedTargetEHolds (rows x c1 other) Mixed.noRecords edge (ids i) (target i k) w)
    (rest : ∀ j, j ∉ Set.range ids → Nonempty (SeedBoundaryCoverE (rows x c1 other) Mixed.noRecords edge j))
    (edge_cover : ∀ e, Nonempty (EdgeBoundaryCover (rows x c1 other) Mixed.noRecords edge e))
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  apply greatest_with_cap_transfers x c1 other edge (targets_with_cap1 target) _ rest edge_cover tao
  intro i k w hit radius
  by_cases first_cap : i = 0 ∧ k.val = 1
  · have index : i = 0 := first_cap.1
    subst i
    have slot : k = 1 := Fin.ext first_cap.2
    subst k
    rw [targets_with_cap1, if_pos first_cap]
    have source : rows x c1 other 2346 = seed 0 x (c1 0) := rows_at_fourier x c1 other 0
    have boundary : wnorm w = (rows x c1 other 2346).r := by
      rw [source]
      exact radius
    exact cap1_atlas control x c1 other edge target_o target_radius target_chart w hit boundary
  · rw [targets_with_cap1, if_neg first_cap]
    exact remaining i k w first_cap hit radius

#print axioms greatest_with_cap1
run_cmd do
  for ax in ← Lean.collectAxioms ``greatest_with_cap1 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.Pilot
"""


def stage():
    (project / consumer.with_suffix(".lean")).write_text(source)


if __name__ == "__main__":
    stage()
    key = "group00-2346-cap1-actual-mixed-global-boundary-field"
    while not (verified(key) and (t / "group00-2346-cap1-actual-global-boundary-kernel.json").is_file()):
        sleep(25)
    build("group00-2346-cap1-called-by-the-global-maximum", project, [module], 8)
    receipt = output(project, consumer, "MUB6Joint.MixedFourier.Pilot.greatest_with_cap1")
    receipt["cap1_import_sha256"] = exact_import(project, consumer, project, provider)
    receipt["global_import_sha256"] = exact_import(
        project, consumer, project, Path("MUB6Joint/Mixed/Group00CapTransfers")
    )
    (t / "group00-cap1-global-maximum-consumer-kernel.json").write_text(
        json.dumps(receipt, indent=2) + "\n"
    )
