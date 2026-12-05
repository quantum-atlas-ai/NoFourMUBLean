"""Discharge the 2346-to-2711 T1 slot with both charts read from the 97-row atlas."""
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re
from time import sleep

from continue_proofs_dec03 import build, t
from extend_four_sc175_with_audited_window_dec05 import exact_import, output, verified

project = t / "sc175-upper-four-source-joint-70cd56c9"
work = t.parent / "mub6-fourier-sc175-20261204"
seal = work / "pursuits/mub6/sources/no-four-mubs/seed_atlas_certificate.json.gz"
sealed_sha = "33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf"
scope = Path("MUB6Joint/Mixed")
provider = Path("MUB6Joint/SideSigns/Cap2346Boundary")
consumer = scope / "Cap1FromOriginal97"
cover = scope / "Coverage97FromRootChecks"
module = ".".join(consumer.parts)
bound = t / "group00-2346-original-cap1-97-index-and-coordinates.json"

lean = """import MUB6Joint.SideSigns.Cap2346Boundary
import MUB6Joint.Mixed.Coverage97FromRootChecks
import MUB6Joint.Mixed.Group00Caps
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.Checked97
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.Step2Topology NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibDev.OpenQuestions.MUB6
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346 (caps)
open MUB6Joint.SideSigns.Cap2346Sides
open MUB6Joint.PilotBox
open MUB6Joint.PilotBox.Cap2346AffineResidual (sourceRadius)

private def sourceIndex : Fin charts.length := ⟨0, by rw [count]; decide⟩
private def targetIndex : Fin charts.length := ⟨33, by rw [count]; decide⟩

private theorem source_row : charts.get sourceIndex = Pilot.chart 0 := rfl
private theorem target_row : charts.get targetIndex = ChartRows.Group08.row2711 := rfl

private theorem source_id : ids sourceIndex = 2346 := by
  unfold ids
  rw [source_row] <;> rfl

private theorem target_id : ids targetIndex = 2711 := by
  unfold ids
  rw [target_row] <;> rfl

variable (roots : SourceTube.RootChecks) (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

private theorem source_radius : (rows roots c1 other 2346).r = sourceRadius := by
  rw [← source_id, rows_at_fourier]
  change ((charts.get sourceIndex).entry.2.val.radius : ℝ) = _
  rw [source_row, Pilot.entry_at] <;> rfl

/-- The physical cap proof is used at both original indices of the 97-row atlas. -/
theorem cap1_boundary_97
    (control : ∀ H : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ i j, (box MUB6Joint.PilotBox.Seed2346.tables (1/2^26) i j).Mem (H i j)) →
      FrobeniusPhysicalBall2346.CenterJets H)
    (w : Fin 4 → ℝ) (hit : (caps 1).Hits (rows roots c1 other 2346).r w)
    (sphere : wnorm w = (rows roots c1 other 2346).r) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2346
      (.seed (.t1 2711 0 nativeRows nativeCols)) w := by
  have radius := source_radius roots c1 other
  refine cap1_boundary control (rows roots c1 other) E ?_ ?_ ?_ ?_ ?_ w (radius ▸ hit) (sphere.trans radius)
  · rw [← source_id, rows_at_fourier]
    change (charts.get sourceIndex).orient = 1
    rw [source_row] <;> rfl
  · intro v
    rw [← source_id, rows_at_fourier]
    change (fun j => ((charts.get sourceIndex).theta j : ℝ)) +
      ((Rat.castHom ℝ).mapMatrix (charts.get sourceIndex).frame).mulVec v = _
    rw [source_row] <;> rfl
  · rw [← target_id, rows_at_fourier]
    change (charts.get targetIndex).orient = 1
    rw [target_row] <;> rfl
  · rw [← target_id, rows_at_fourier]
    change ((charts.get targetIndex).entry.2.val.radius : ℝ) = _
    rw [target_row] <;> rfl
  · intro v
    rw [← target_id, rows_at_fourier]
    change (fun j => ((charts.get targetIndex).theta j : ℝ)) +
      ((Rat.castHom ℝ).mapMatrix (charts.get targetIndex).frame).mulVec v = _
    rw [target_row]

/-- At slot 1 use the original T1 transfer, and retain the supplied target at every other slot. -/
noncomputable def targets2346 (otherTargets : Fin 58 → SeedTargetE (Fin 2775) Empty (Fin 1))
    (k : Fin 58) : SeedTargetE (Fin 2775) Empty (Fin 1) :=
  if k = 1 then .seed (.t1 2711 0 nativeRows nativeCols) else otherTargets k

/-- Global coverage in the 97-row atlas consumes the physical certificate of cap 1 through the boundary field. -/
theorem greatest_with_2346_cap1
    (control : ∀ H : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ i j, (box MUB6Joint.PilotBox.Seed2346.tables (1/2^26) i j).Mem (H i j)) →
      FrobeniusPhysicalBall2346.CenterJets H)
    (targets : Fin 58 → SeedTargetE (Fin 2775) Empty (Fin 1))
    (remainingCaps : ∀ k : Fin 58, k ≠ 1 → ∀ w,
      (caps k).Hits (rows roots c1 other 2346).r w →
      wnorm w = (rows roots c1 other 2346).r →
      SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2346 (targets k) w)
    (rest : ∀ j : Fin 2775, j ≠ 2346 →
      Nonempty (SeedBoundaryCoverE (rows roots c1 other) Mixed.noRecords E j))
    (edges : ∀ e, Nonempty (EdgeBoundaryCover (rows roots c1 other) Mixed.noRecords E e))
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  apply greatest roots c1 other E _ edges tao
  intro j
  by_cases at_source : j = 2346
  · subst j
    refine ⟨{ β := Fin 58,
      box := fun k => {w | (caps k).Hits (rows roots c1 other 2346).r w},
      tgt := targets2346 targets, hcover := ?_, htransfer := ?_ }⟩
    · intro w sphere
      have radius := source_radius roots c1 other
      have sphere' : wnorm w = ((Group00.records.get 0).2.val.radius : ℝ) := sphere.trans radius
      obtain ⟨k,hit⟩ := PilotCaps.covers 0 sphere'
      exact ⟨k, radius.symm ▸ hit⟩
    · intro k w hit sphere
      by_cases first_cap : k = 1
      · subst k
        rw [targets2346, if_pos rfl]
        exact cap1_boundary_97 roots c1 other E control w hit sphere
      · rw [targets2346, if_neg first_cap]
        exact remainingCaps k first_cap w hit sphere
  · exact rest j at_source

#print axioms cap1_boundary_97
#print axioms greatest_with_2346_cap1
run_cmd do
  for decl in #[``cap1_boundary_97, ``greatest_with_2346_cap1] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.Checked97
"""


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def rationals(line):
    return list(map(Fraction, re.findall(r"-?\d+/\d+", line)))


def check_released_fields():
    assert sha(seal) == sealed_sha
    with gzip.open(seal) as f:
        seeds = json.load(f)["seeds"]
    chart_ids = json.loads((t / "mub6-current-97-after-original-roots/source-bindings.json").read_bytes())
    assert chart_ids["original_indices"].index(2346) == 0
    assert chart_ids["original_indices"].index(2711) == 33
    checks = {}
    for index, group in ((2346, "00"), (2711, "08")):
        path = project / scope / "ChartRows" / f"Group{group}.lean"
        source = path.read_text()
        row = re.search(rf"^def row{index} : SourceRow where\n(.*?)(?=\n\n|\Z)", source, re.M | re.S)[1]
        frame = re.search(rf"^private def frame{index} : .*", source, re.M)[0]
        raw = seeds[index]
        assert rationals(re.search(r"^  theta := .*$", row, re.M)[0]) == [
            Fraction.from_float(float.fromhex(x)) for x in raw["theta0"]
        ]
        assert rationals(frame) == [Fraction.from_float(float.fromhex(x)) for x in raw["Mth"]]
        assert f"  orient := {raw['o']}" in row
        assert f"  entry := ({index}, " in row
        checks[index] = {"chart_sha256": sha(path), "radius": str(Fraction.from_float(float.fromhex(raw["r"])))}
    src = seeds[2346]
    cap = src["caps"]["caps"][1]
    link = src["transfers"][cap["group_index"]]
    assert (link["kind"], link["target"], link["g"]) == ("T1", 2711, "id")
    assert link["rows"] == [2, 1, 0] and link["cols"] == [5, 1, 4] and link["wind"] == [-1, -1, -1, 0]
    bound.write_text(json.dumps({"snapshot_sha256": sealed_sha,
        "source_slot": 0, "target_slot": 33, "cap_slot": 1,
        "cap": cap, "transfer": link, "checked_rows": checks, "scope": "Exact released data readback"}, indent=2) + "\n")


def stage():
    check_released_fields()
    (project / consumer.with_suffix(".lean")).write_text(lean)


if __name__ == "__main__":
    stage()
    dependencies = ("group00-2346-cap1-actual-mixed-global-boundary-field",
                    "published-fourier-97-global-atlas-from-root-checks")
    while not all(map(verified, dependencies)):
        sleep(30)
    build("published-fourier-97-global-uses-cap1-at-both-its-actual-indices", project, [module], 8)
    proof = output(project, consumer, "MUB6Joint.MixedFourier.Checked97.greatest_with_2346_cap1")
    proof["released_inputs_sha256"] = sha(bound)
    proof["boundary_import_sha256"] = exact_import(project, consumer, project, provider)
    proof["atlas_import_sha256"] = exact_import(project, consumer, project, cover)
    (t / "group00-2346-first-cap-actual-97-row-global-kernel.json").write_text(
        json.dumps(proof, indent=2) + "\n"
    )
