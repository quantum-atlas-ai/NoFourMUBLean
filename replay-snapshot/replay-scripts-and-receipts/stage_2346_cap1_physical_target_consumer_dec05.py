"""Consume the smaller physical source graph in the exact target of the published first cap."""
import json
from pathlib import Path
import re
from time import sleep

from continue_proofs_dec03 import build, t
from extend_four_sc175_with_audited_window_dec05 import exact_import, output, verified

geometry = t / "group00-geometry-qa"
project = t / "sc175-upper-four-source-joint-70cd56c9"
name = Path("MUB6Joint/SideSigns/Cap2346PhysicalTarget")
module = ".".join(name.parts)

source = """import MUB6Joint.SideSigns.Cap2346MixedTarget
import MUB6Joint.PilotBox.Cap2346SmallGraph
import MUB6Joint.PilotBox.Cap2346AffineResidual.PhysicalTransfer
import MUB6Joint.PilotBox.Cap2346WeightedOnBall
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.SideSigns.Cap2346Sides

open Matrix Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas Metric
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346 (caps)
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open MUB6Joint.PilotBox
open MUB6Joint.PilotBox.Cap2346AffineResidual
open MUB6Joint.PilotBox.Cap2346Subdiv
open MUB6Joint.MixedFourier.ChartRows.Group08 (row2711)
open GramContinuation (Phase gram phaseMatrix6)
open PhysicalNormalMap (Parameters)
open MatchedChart (chart)
open MatchedPhaseError (flatten tangent)
open NormalBasis (horizontal normalCombination)
open Cap2346Output (normal_output normal_read)
open CornerOutputMatrix (action)

private theorem native_hadamard (Q : Phase) (physical : gram Q = (6 : ℂ) • 1) :
    Hadamard6.IsHadamard (phaseMat (nativePhase Q)) := by
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  constructor
  · intro i j
    simp [phaseMat, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  · change (phaseMatrix6 Q).submatrix e e * ((phaseMatrix6 Q).submatrix e e)ᴴ = _
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    change (gram Q).submatrix e e = _
    rw [physical]
    change (6 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ).submatrix e e = _
    rw [Matrix.submatrix_one_equiv]

private theorem from_phase_budget (Q : Phase) (w : Fin 4 → ℝ)
    (budget : ‖flatten Q - flatten (NormalGram.lift Group00.seed2346.phases) -
      flatten (tangent (Envelope.directions Group00.seed2346) (WithLp.toLp 2 w))‖ <
      (Group00.seed2346.normal : ℝ)) : InTube Q w := by
  intro i j
  let E := Q - NormalGram.lift Group00.seed2346.phases -
    tangent (Envelope.directions Group00.seed2346) (WithLp.toLp 2 w)
  have inside : ‖flatten E‖ < (Group00.seed2346.normal : ℝ) := by
    simpa only [E, map_sub] using budget
  have pointwise : |E i j| ≤ (Group00.seed2346.normal : ℝ) :=
    (PiLp.norm_apply_le (flatten E) (i,j)).trans inside.le
  have read : tangent (Envelope.directions Group00.seed2346) (WithLp.toLp 2 w) i j =
      ∑ k, (((Group00.seed2346.frame.u i j k : ℚ) / Group00.seed2346.frame.den : ℚ) : ℝ) * w k := by
    simp only [tangent, Envelope.directions, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp, Rat.cast_div, Rat.cast_intCast]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  change |Q i j - (Group00.seed2346.phases i j : ℝ) -
    ∑ k, (((Group00.seed2346.frame.u i j k : ℚ) / Group00.seed2346.frame.den : ℚ) : ℝ) * w k|
      ≤ (Group00.seed2346.normal : ℝ)
  simpa only [E, Matrix.sub_apply, read, NormalGram.lift, Matrix.map_apply, Rat.coe_castHom] using pointwise

open SourceChartCoordinates (seedRead)
open SourceEnclosure (sourceAngles)
/-- All source and target readouts use the same physically corrected phase. -/
theorem physical_coordinates
    (control : ∀ H : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ i j, (box MUB6Joint.PilotBox.Seed2346.tables (1/2^26) i j).Mem (H i j)) →
      FrobeniusPhysicalBall2346.CenterJets H)
    (w : Fin 4 → ℝ) (sphere : ∑ i, (w i)^2 = sourceRadius^2)
    (hit : (caps 1).Hits sourceRadius w) :
    ∃ Q : Phase, Hadamard6.IsHadamard (phaseMat (nativePhase Q)) ∧ InTube Q w ∧
      (∀ j, SideGram.cis (((fun i => ((MUB6Joint.MixedFourier.Pilot.chart 0).theta i : ℝ)) +
        ((Rat.castHom ℝ).mapMatrix (MUB6Joint.MixedFourier.Pilot.chart 0).frame).mulVec w) j) =
        SideGram.cis (seedRead j Q)) ∧
      ‖flatten Q - flatten (NormalGram.lift Group00.seed2346.phases) -
        flatten (tangent (Envelope.directions Group00.seed2346) (WithLp.toLp 2 w))‖ <
        (Group00.seed2346.normal : ℝ) ∧
      (∑ i, ((targetRead Q + targetOffset Real.pi) i)^2) < 1 := by
  obtain ⟨H,q,f,base,first,physical,rectangle,close,graph⟩ := Cap2346SmallGraph.physical_graph control
  let p : Parameters := WithLp.toLp 2 w
  have norm_p : ‖p‖ ≤ sourceRadius := by
    apply (sq_le_sq₀ (norm_nonneg _) radius_pos.le).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sphere.le
  have pin : p ∈ closedBall 0 (Group00.seed2346.radius : ℝ) := by
    change dist p 0 ≤ sourceRadius
    simpa only [dist_zero_right] using norm_p
  obtain ⟨small,gram_eq,angles,budget⟩ := graph p pin
  let z := f p
  let Q := chart (horizontal q) tangentFrame phaseHessian p z
  have gram_Q : gram Q = (6 : ℂ) • 1 := gram_eq
  have had : Hadamard6.IsHadamard (phaseMat (nativePhase Q)) := native_hadamard Q gram_Q
  have affine : InTube Q w := from_phase_budget Q w budget
  have center : ‖flatten (horizontal q - storedPhase)‖ ≤ (1/480000 : ℝ) := close
  have correction : ‖targetRead (normalCombination fun j => z j)‖ ≤
      (21450745506647/375000000000000 : ℝ) := by
    have reads : targetRead (normalCombination fun j => z j) = action normal_output z :=
      normal_read z
    rw [reads]
    exact (Cap2346WeightedOnBall.correction q H base first physical rectangle p norm_p z
      small.le gram_Q).trans (by norm_num)
  have target_inside : ∑ i, ((targetRead Q + targetOffset Real.pi) i)^2 < 1 :=
    transfer_inside (horizontal q) w z sphere hit center correction
  refine ⟨Q,had,affine,?_,budget,target_inside⟩
  intro j
  simpa only [sourceAngles, Matrix.mulVec, dotProduct, Pi.add_apply, p, WithLp.ofLp_toLp] using angles j

/-- The physical continuation on the original first cap enters the installed target chart 2711. -/
theorem physical_cap1
    (control : ∀ H : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ i j, (box MUB6Joint.PilotBox.Seed2346.tables (1/2^26) i j).Mem (H i j)) →
      FrobeniusPhysicalBall2346.CenterJets H)
    (exclude : row2711.AffineExclusion) (matched : row2711.Matched)
    (w : Fin 4 → ℝ) (sphere : ∑ i, (w i)^2 = sourceRadius^2)
    (hit : (caps 1).Hits sourceRadius w) :
    ∃ Q : Phase, Hadamard6.IsHadamard (phaseMat (nativePhase Q)) ∧ InTube Q w ∧
      Mixed.SeedInterior (row2711.ofAffine exclude matched) (gfun 0 (phaseMat (nativePhase Q))) := by
  obtain ⟨Q,had,affine,_,_,inside⟩ := physical_coordinates control w sphere hit
  let p : Parameters := WithLp.toLp 2 w
  have norm_p : ‖p‖ ≤ sourceRadius := by
    apply (sq_le_sq₀ (norm_nonneg _) radius_pos.le).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sphere.le
  have direction (i : Fin 4) : |w i| ≤ (Group00.seed2346.radius : ℝ) :=
    (PiLp.norm_apply_le p i).trans norm_p
  exact ⟨Q,had,affine,enters_2711 exclude matched Q w direction affine had inside⟩

#print axioms physical_coordinates
#print axioms physical_cap1
run_cmd do
  for decl in #[``physical_coordinates, ``physical_cap1] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns.Cap2346Sides
"""


readback = Path("MUB6Joint/SideSigns/Cap2346PhysicalReadback")
readback_key = "group00-2346-original-cap-physical-source-and-target-readouts"


def stage():
    marker = "/-- The physical continuation on the original first cap enters"
    end = "#print axioms physical_coordinates"
    first, last = source.split(marker)
    body, _ = last.split(end)
    physical = first.replace("import MUB6Joint.SideSigns.Cap2346MixedTarget",
                             "import MUB6Joint.SideSigns.Cap2346Native\nimport MUB6Joint.Mixed.Group00Charts")
    physical = physical.replace("open MUB6Joint.MixedFourier.ChartRows.Group08 (row2711)\n", "")
    physical += '''#print axioms physical_coordinates
run_cmd do
  for ax in ← Lean.collectAxioms ``physical_coordinates do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns.Cap2346Sides
'''
    boundary = '''import MUB6Joint.SideSigns.Cap2346PhysicalReadback
import MUB6Joint.SideSigns.Cap2346MixedTarget
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.SideSigns.Cap2346Sides
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346 (caps)
open MUB6Joint.PilotBox
open MUB6Joint.PilotBox.Cap2346AffineResidual (sourceRadius radius_pos)
open MUB6Joint.MixedFourier.ChartRows.Group08 (row2711)
open GramContinuation (Phase)
open PhysicalNormalMap (Parameters)

''' + marker + body + '''#print axioms physical_cap1
run_cmd do
  for ax in ← Lean.collectAxioms ``physical_cap1 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns.Cap2346Sides
'''
    (project/readback.with_suffix(".lean")).write_text(physical)
    (project/name.with_suffix(".lean")).write_text(boundary)


def import_geometry(module):
    visited = set()
    pending = [module]
    while pending:
        name = pending.pop()
        if name in visited or not name.startswith("MUB6Joint."):
            continue
        visited.add(name)
        file = Path(*name.split(".")).with_suffix(".lean")
        a, b = geometry/file, project/file
        if not b.is_file():
            assert a.is_file(), name
            b.parent.mkdir(parents=True, exist_ok=True)
            b.write_bytes(a.read_bytes())
        if a.is_file() and a.read_bytes() != b.read_bytes():
            raise RuntimeError(f"The current assembly has a different source for {name}.")
        pending.extend(re.findall(r"^(?:public |meta )?import (\S+)$",b.read_text(),re.M))


if __name__ == "__main__":
    stage()
    keys = (
        "group00-2346-cap-physical-continuation-retains-the-smaller-normal-radius",
        "group00-2346-weighted-normal-correction-on-original-ball",
    )
    while not all(map(verified,keys)):
        sleep(25)
    for module_name in ("MUB6Joint.PilotBox.Cap2346WeightedOnBall",
                        "MUB6Joint.PilotBox.Cap2346AffineResidual.PhysicalTransfer"):
        import_geometry(module_name)
    build(readback_key, project, [".".join(readback.parts)], 8)
    evidence = output(project, readback, "MUB6Joint.SideSigns.Cap2346Sides.physical_coordinates")
    direct_imports = (
        "MUB6Joint.SideSigns.Cap2346Native",
        "MUB6Joint.Mixed.Group00Charts",
        "MUB6Joint.PilotBox.Cap2346SmallGraph",
        "MUB6Joint.PilotBox.Cap2346AffineResidual.PhysicalTransfer",
        "MUB6Joint.PilotBox.Cap2346WeightedOnBall",
    )
    evidence["actual_imports"] = {
        imported: exact_import(project, readback, project, Path(*imported.split(".")))
        for imported in direct_imports
    }
    (t / "group00-2346-cap1-exact-physical-coordinate-readbacks.json").write_text(
        json.dumps(evidence, indent=2) + "\n"
    )
    while not verified("group00-2346-cap001-enters-2711-in-the-global-mixed-atlas"):
        sleep(25)
    build("group00-2346-physical-first-cap-enters-the-installed-2711-chart",project,[module],8)
    theorem = "MUB6Joint.SideSigns.Cap2346Sides.physical_cap1"
    evidence = output(project, name, theorem)
    direct_imports = (
        "MUB6Joint.SideSigns.Cap2346MixedTarget",
        "MUB6Joint.SideSigns.Cap2346PhysicalReadback",
    )
    evidence["actual_imports"] = {
        imported: exact_import(project, name, project, Path(*imported.split(".")))
        for imported in direct_imports
    }
    receipt = t / "group00-2346-physical-first-cap-2711-atlas-kernel.json"
    receipt.write_text(json.dumps(evidence, indent=2) + "\n")
