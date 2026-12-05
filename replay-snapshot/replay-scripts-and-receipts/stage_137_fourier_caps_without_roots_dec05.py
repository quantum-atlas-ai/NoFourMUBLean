"""Check the released T0 transfers and endpoints without rebuilding the SC175 root cover."""
from hashlib import sha256
import json
from pathlib import Path
import re

from continue_proofs_dec03 import build, t

branch = t.parent / "mub6-fourier-sc175-20261204"
joint = t / "sc175-upper-four-source-joint-70cd56c9"
frozen = t / "137-original-fourier-internal-transfers"
oq_dir = Path("QatlibOpenQuestions/OpenQuestions/MUB6")
joint_dir = Path("MUB6Joint/Mixed")
oq_prefix = ".".join(oq_dir.parts)
joint_prefix = ".".join(joint_dir.parts)
namespace = "MUB6Joint.MixedFourier.AffineCaps"
keys = json.loads((frozen / "actual-137-caps-inputs.json").read_bytes())
data = json.loads((frozen / "fourier-internal-cap-index.json").read_bytes())
def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def same_or_write(path, payload):
    if path.is_file():
        assert path.read_bytes() == payload, path
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(payload)


core = """import MUB6Joint.Mixed.ChartT0
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.AffineCaps
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas (Cap)
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX

/-- Equality of a released rational endpoint and the stored parameter chart. -/
structure EndpointData (row : SourceRow) (chart : RationalChart) : Prop where
  radius : row.entry.2.val.radius = chart.radius
  center : ∀ i, row.theta i = chart.center i
  frame : ∀ i j, row.frame i j = chart.frame i j
  orient : (row.orient : ℤ) = chart.orientation

/-- The exact cap check and both bindings to the released endpoint charts. -/
structure CheckedT0 (source target : SourceRow) (cap : Cap) (transfer : ChartedEntry) : Prop where
  valid : transfer.Valid
  named : NamesCap transfer cap
  source : EndpointData source transfer.sourceChart
  target : EndpointData target transfer.targetChart

/-- The named cap transfers between its two installed local certificates. -/
theorem CheckedT0.holds {σ : Type} {S : σ → Mixed.SeedBallCert}
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    {src dst : σ} {source target : SourceRow} {cap : Cap} {transfer : ChartedEntry}
    (ready : CheckedT0 source target cap transfer)
    (sx : source.AffineExclusion) (dx : target.AffineExclusion)
    (sm : source.Matched) (dm : target.Matched)
    (hs : S src = source.ofAffine sx sm) (hd : S dst = target.ofAffine dx dm)
    {w : Fin 4 → ℝ} (sphere : wnorm w = (S src).r) (hit : cap.Hits (S src).r w) :
    SeedTargetEHolds S Mixed.noRecords E src (.seed (.t0 dst transfer.winding)) w := by
  apply t0_holds S E ready.valid ready.named ?_ ?_ sphere hit
  · rw [hs]
    exact realizes_affine _ source sx sm ready.source.radius ready.source.center
      ready.source.frame ready.source.orient
  · rw [hd]
    exact realizes_affine _ target dx dm ready.target.radius ready.target.center
      ready.target.frame ready.target.orient

#print axioms CheckedT0.holds
run_cmd do
  for ax in ← Lean.collectAxioms ``CheckedT0.holds do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.AffineCaps
"""


def source_files(i):
    label = f"Seed{i}"
    polar = f"/PolarAtlasBatch/{label}/"
    witness = f"/FourierT0/{label}.lean"
    for name, expected in keys.items():
        if polar in name or name.endswith(witness):
            local = Path(name)
            original = frozen / local
            assert digest(original) == expected
            yield local, original.read_bytes()


def stage():
    same_or_write(joint / joint_dir / "VerifiedT0Data.lean", core.encode())
    chart_files = sorted((joint / joint_dir / "ChartRows").glob("Group*.lean"))
    assert len(chart_files) == 25
    seed_groups = {}
    for file in chart_files:
        for seed in re.findall(r"^def row(\d+) : SourceRow where", file.read_text(), re.M):
            assert int(seed) not in seed_groups
            seed_groups[int(seed)] = file.stem
    assert len(seed_groups) == 97
    row_count = 0
    targets = {}
    for key, content in data["remaining"].items():
        i = int(key)
        for local, payload in source_files(i):
            same_or_write(branch / local, payload)
        groups = {seed_groups[i]} | {seed_groups[cap["target_seed"]] for cap in content["entries"]}
        index = f"Seed{i}"
        imports = [
            f"{joint_prefix}.VerifiedT0Data", f"{oq_prefix}.FourierT0.{index}",
            f"{oq_prefix}.PolarAtlasBatch.{index}.Tables", "Mathlib.Tactic.FinCases",
            "Lean.Util.CollectAxioms",
            *(f"{joint_prefix}.ChartRows.{group}" for group in sorted(groups)),
        ]
        opens = f"""set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace {namespace}.{index}
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard{i}to{i+1}
"""
        output = ["\n".join(f"import {name}" for name in imports), opens]
        names = []
        for cap in content["entries"]:
            j, k = cap["cap"], cap["target_seed"]
            row = f"row{i}cap{j}"
            statement = f"""/-- The original cap {j} of seed {i} uses the published target {k}. -/
theorem cap{j} : CheckedT0 {seed_groups[i]}.row{i} {seed_groups[k]}.row{k}
    ({index}.caps {j}) {row} := by
  refine ⟨{row}_valid, ?_, ?_, ?_⟩
  · unfold NamesCap
    decide +kernel
  all_goals
    constructor
    · decide +kernel
    · intro a
      fin_cases a <;> decide +kernel
    · intro a b
      fin_cases a <;> fin_cases b <;> decide +kernel
    · decide +kernel
"""
            output.append(statement)
            names.append(f"cap{j}")
        axiom_list = ", ".join(chr(96)*2 + name for name in names)
        output.append(f"""run_cmd do
  for thm in #[{axiom_list}] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end {namespace}.{index}
""")
        module = f"{joint_prefix}.VerifiedT0.{index}"
        artifact = joint / Path(*module.split(".")).with_suffix(".lean")
        same_or_write(artifact, "\n".join(output).encode())
        targets[i] = module
        row_count += len(names)
    assert len(targets) == 44 and row_count == 137
    return targets


if __name__ == "__main__":
    targets = stage()
    print("Bound all 137 released transfer rows and their exact source and target chart definitions.", flush=True)
    for first in (2649,):
        build(f"fourier-original-t0-endpoint-data-{first}", joint, [targets[first]], 6)
    for i, module in targets.items():
        if i != 2649:
            try:
                build(f"fourier-original-t0-endpoint-data-{i}", joint, [module], 6)
            except RuntimeError as exc:
                print(exc, flush=True)
