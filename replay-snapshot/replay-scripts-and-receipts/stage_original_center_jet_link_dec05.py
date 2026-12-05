"""Turn the physical center linear matrix bounds into continuation jet bounds."""
from pathlib import Path
import re

from continue_proofs_dec03 import build, t
from stage_published_tangent_controls_dec05 import prefix, project, named, pilot
from export_fourier_wholeball_scalar_rows import published_indices

base = pilot.relative_to(project)
shared = prefix + "CenterProjectionJets"


def stage():
    existing = (pilot / "CenterJets2346.lean").read_text()
    begin = existing.index("private theorem normal_origin")
    end = existing.index("/-- For the exact physical phase products")
    definitions = existing[begin:end]
    for old, doc in [
        ("normal_origin", "The normal-action coefficient at the center is the physical projected derivative."),
        ("tangent_origin", "The first predictor coefficient at the center is the physical projected derivative."),
        ("normal_direction", "The frozen normal direction is the vector of exact normal-basis columns."),
    ]:
        definitions = definitions.replace("private theorem " + old,
            f"/-- {doc} -/\ntheorem {old}")
    common = f"""import MUB6Joint.PilotBox.FirstOrderGram
import MUB6Joint.PilotBox.QuadraticRayJacobian
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace {shared}
open Matrix Polynomial
open QatlibOpenQuestions.MUB6.SeedAtlas
open DirectDifference (centerProducts normalLift rowDerivative)
open GramVariation (Phase delta)
open ProjectedPredictor (Normal projected)
open HigherJets (project)
open NormalBasis (normalColumn frame_int expanded xscale)
open QuadraticRayJacobian (normalWeight)
open FirstOrderGram (horizontalDirection phaseColumns)

""" + definitions + f"""
run_cmd do
  for decl in #[``normal_origin, ``tangent_origin, ``normal_direction] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end {shared}
"""
    named(base / "CenterProjectionJets.lean", common.encode())
    targets = {}
    for pos, i in enumerate(published_indices()):
        if pos < 4:
            continue
        group = f"Group{pos//4:02}"
        filename = f"Linear{i}"
        existing = (pilot / "PublishedCenters" / (filename + ".lean")).read_text()
        assert re.search(rf"private abbrev inv := TangentArithmetic\.Seed{i}\.inverse", existing)
        content = f"""import {prefix}PublishedCenters.{filename}
import {shared}
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace {prefix}PublishedCenters.Seed{i}

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center PublishedFlat.Physical Trig.Record{i}
open DirectDifference (centerProducts normalLift)
open GramVariation (Phase delta)
open ProjectedPredictor (Normal projected)
open PhysicalNormalMap (Parameters)
open HigherJets (project)
open NormalBasis (normalColumn expanded xscale)
open QuadraticRayJacobian (normalWeight)
open FirstOrderGram (horizontalDirection)
open TangentArithmetic

private abbrev projection := TangentDefect.leftMatrix TangentArithmetic.Seed{i}.inverse
private abbrev correctedColumns := corrected {group}.seed{i}.frame TangentArithmetic.Seed{i}.frameCorners
private abbrev columnScale := correctedScale {group}.seed{i}.frame

/-- The original physical side completion supplies both center jets used for continuation. -/
theorem center_jets (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε)
    (p : Parameters) (b : Phase) (n : Normal) :
    let H := whole (rationalPoint horizontalTheta) h v
    let a := horizontalDirection correctedColumns columnScale p
    ‖n - projected projection (normalWeight (centerProducts H) (normalLift normalColumn n))
      (delta a) (delta b) 0 0‖ ≤ ‖n‖ / 2048 ∧
    ‖projected projection (centerProducts H) (delta a) (delta b) 1 0‖ ≤ (1/65536 : ℝ) * ‖p‖ := by
  dsimp only
  have source := center_gram_linear h v hh hv
  constructor
  · rw [CenterProjectionJets.normal_origin, CenterProjectionJets.normal_direction, FirstOrderGram.action]
    exact source.1 n
  · rw [CenterProjectionJets.tangent_origin, FirstOrderGram.action]
    exact source.2 p

#print axioms center_jets
run_cmd do
  for ax in ← Lean.collectAxioms ``center_jets do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end {prefix}PublishedCenters.Seed{i}
"""
        name = f"LinearJets{i}"
        named(base / "PublishedCenters" / (name + ".lean"), content.encode())
        targets.setdefault(group, []).append(prefix + f"PublishedCenters.{name}")
    assert sum(map(len, targets.values())) == 93
    return targets


if __name__ == "__main__":
    targets = stage()
    build("published-fourier-common-physical-center-jet-formulas", project, [shared], 4)
    for group, names in targets.items():
        try:
            build(f"published-fourier-{group.lower()}-original-center-jets", project, names, 6)
        except RuntimeError as exc:
            print(group, exc, flush=True)
