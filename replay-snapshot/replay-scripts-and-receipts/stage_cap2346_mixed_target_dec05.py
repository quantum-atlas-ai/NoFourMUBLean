"""Connect the audited cap corner and target coordinates inside the mixed atlas."""
from pathlib import Path
import re

from continue_proofs_dec03 import build, t

source = t / "group00-geometry-qa"
project = t / "sc175-upper-four-source-joint-70cd56c9"
root = "MUB6Joint.PilotBox.Cap2346Subdiv.TargetChart2711"
modules = set()


def install(module):
    if module in modules or not module.startswith("MUB6Joint."):
        return
    modules.add(module)
    path = Path(*module.split(".")).with_suffix(".lean")
    src = source / path
    if not src.is_file():
        assert (project / path).is_file(), module
        return
    dst = project / path
    data = src.read_bytes()
    if dst.is_file():
        if dst.read_bytes() != data:
            assert module in {root, "MUB6Joint.PilotBox.Cap2346Subdiv.TargetReadout"}
            dst.write_bytes(data)
    else:
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
    for imported in re.findall(r"^(?:public )?import (\S+)$", data.decode(), re.M):
        install(imported)


def stage():
    install(root)
    path = project / "MUB6Joint/SideSigns/Cap2346MixedTarget.lean"
    path.write_text("""import MUB6Joint.SideSigns.Cap2346CornerIn
import MUB6Joint.PilotBox.Cap2346Subdiv.TargetChart2711
import MUB6Joint.Mixed.Transfer
import MUB6Joint.Mixed.AffineCertificate
import MUB6Joint.Mixed.ChartRows.Group08
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.SideSigns.Cap2346Sides

open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2
open MUB6Joint.PilotBox.Cap2346Subdiv
open MUB6Joint.MixedFourier.ChartRows.Group08 (row2711)
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- A checked cap-1 output enters the exact published target of the mixed atlas. -/
theorem lands_2711 (exclude : row2711.AffineExclusion) (matched : row2711.Matched)
    (Q : Square ℝ) (w : Fin 4 → ℝ)
    (hw : ∀ i, |w i| ≤ (Group00.seed2346.radius : ℝ)) (tube : InTube Q w)
    (had : Hadamard6.IsHadamard (phaseMat (nativePhase Q)))
    (inside : ∑ i, ((targetRead Q + targetOffset Real.pi) i)^2 < 1) :
    Mixed.CornerIn (row2711.ofAffine exclude matched) 0 nativeRows nativeCols
      (phaseMat (nativePhase Q)) := by
  let v := parameter2711 Q
  have norm_eq : wnorm (fun i => v i) = ‖v‖ := by
    simp only [wnorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  have hlt : wnorm (fun i => v i) < (row2711.ofAffine exclude matched).r := by
    rw [norm_eq]
    exact parameter_inside Q inside
  have phase_eq :
      (row2711.ofAffine exclude matched).θ (fun i => v i) =
        cornerTheta (gphase 0 (nativePhase Q)) nativeRows nativeCols +
          (2 * Real.pi) • fun i => (capWinding i : ℝ) := by
    have hcenter : row2711.theta = targetCenter := rfl
    have hframe : row2711.frame = frame2711 := rfl
    funext i
    change (row2711.theta i : ℝ) +
      (((Rat.castHom ℝ).mapMatrix row2711.frame) *ᵥ (fun j => v j)) i = _
    rw [hcenter, hframe, native_readout]
    exact parameter_readout Q i
  have signs := native_signed Q w hw tube had
  have orientation : osgn (row2711.ofAffine exclude matched).o = 1 := by
    change osgn (1 : ℤˣ) = 1
    norm_num [osgn]
  refine ⟨⟨fun i => v i, hlt, ?_⟩, ?_, ?_⟩
  · rw [leadingBlock_cornerMat_phaseMat, phase_eq, seedOf_add_winding]
  · rw [orientation, one_mul]
    linarith only [signs.1]
  · rw [orientation, neg_mul, one_mul]
    linarith only [signs.2]

/-- The mixed atlas' own interior transfer consumes the original target condition. -/
theorem enters_2711 (exclude : row2711.AffineExclusion) (matched : row2711.Matched)
    (Q : Square ℝ) (w : Fin 4 → ℝ)
    (hw : ∀ i, |w i| ≤ (Group00.seed2346.radius : ℝ)) (tube : InTube Q w)
    (had : Hadamard6.IsHadamard (phaseMat (nativePhase Q)))
    (inside : ∑ i, ((targetRead Q + targetOffset Real.pi) i)^2 < 1) :
    Mixed.SeedInterior (row2711.ofAffine exclude matched) (gfun 0 (phaseMat (nativePhase Q))) :=
  Mixed.seedInterior_of_cornerIn had (lands_2711 exclude matched Q w hw tube had inside)

#print axioms lands_2711
#print axioms enters_2711
run_cmd do
  for decl in #[``lands_2711, ``enters_2711] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns.Cap2346Sides
""")


if __name__ == "__main__":
    exit_marker = t / "group00-2346-cap001-actual-2711-parameter-and-winding.exit"
    if not exit_marker.is_file() or exit_marker.read_text().strip() != "0":
        raise SystemExit("The target coordinate check has not finished.")
    stage()
    build("group00-2346-cap001-enters-2711-in-the-global-mixed-atlas", project,
          ["MUB6Joint.SideSigns.Cap2346MixedTarget"], 8)
