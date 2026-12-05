"""Install the smaller physical graph at the exact 2346 source row."""
import json
from pathlib import Path
from time import sleep

from continue_proofs_dec03 import build, t
from extend_four_sc175_with_audited_window_dec05 import exact_import, output, verified

project = t / "sc175-upper-four-source-joint-70cd56c9"
provider = Path("MUB6Joint/PilotBox/Cap2346SmallGraph")
consumer = Path("MUB6Joint/SideSigns/Cap2346SmallMatched")
module = ".".join(consumer.parts)

source = """import MUB6Joint.PilotBox.Cap2346SmallGraph
import MUB6Joint.SideSigns.SourceBridge
import MUB6Joint.Mixed.Group00Coverage
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.SideSigns.Cap2346SmallMatched
open Matrix Metric Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open MUB6Joint.PilotBox
open MUB6Joint.MixedFourier.Pilot
open GramContinuation (Phase gram)
open MatchedPhaseError (flatten tangent)
open SourceEnclosure (sourceAngles)
open ObservedSides (sourcePoint)

/-- The smaller physical graph realizes the original matched chart at source index zero. -/
theorem matched
    (control : ∀ H : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ i j, (box MUB6Joint.PilotBox.Seed2346.tables (1/2^26) i j).Mem (H i j)) →
      FrobeniusPhysicalBall2346.CenterJets H) : MatchedChart 0 := by
  obtain ⟨H,q,f,base,first,physical,rectangle,close,graph⟩ := Cap2346SmallGraph.physical_graph control
  apply MUB6Joint.SideSigns.Pilot.from_source_gram 0
  intro w hw
  have inside : sourcePoint w ∈ closedBall 0 (Group00.seed2346.radius : ℝ) := by
    change dist (sourcePoint w) 0 ≤ _
    rw [dist_zero_right, EuclideanSpace.norm_eq]
    simpa only [sourcePoint, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, wnorm] using hw
  obtain ⟨_,hGram,corners,error⟩ := graph (sourcePoint w) inside
  refine ⟨_,hGram,?_,?_⟩
  · intro j
    simpa only [sourceAngles, Matrix.mulVec, dotProduct, Pi.add_apply, sourcePoint] using corners j
  · exact error

/-- The SC175 exclusion checks membership in the original 2346 ball using the smaller graph. -/
theorem excludes
    (control : ∀ H : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ i j, (box MUB6Joint.PilotBox.Seed2346.tables (1/2^26) i j).Mem (H i j)) →
      FrobeniusPhysicalBall2346.CenterJets H)
    (sc175 : XExclusion (7/40)) {K : Mat6} (within : (seed 0 sc175 (matched control)).Ball K) :
    ¬ QuartetEdge K :=
  (seed 0 sc175 (matched control)).excludes within

#print axioms matched
#print axioms excludes
run_cmd do
  for decl in #[``matched, ``excludes] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns.Cap2346SmallMatched
"""


def stage():
    path = project / consumer.with_suffix(".lean")
    if path.is_file():
        assert path.read_text() == source
    else:
        path.write_text(source)


if __name__ == "__main__":
    stage()
    key = "group00-2346-cap-physical-continuation-retains-the-smaller-normal-radius"
    while not verified(key):
        sleep(25)
    build("group00-2346-smaller-physical-graph-at-the-original-sc175-source", project, [module], 8)
    receipt = output(project, consumer, module + ".excludes")
    receipt["graph_import_sha256"] = exact_import(project, consumer, project, provider)
    (t / "group00-2346-small-graph-original-sc175-source-kernel.json").write_text(
        json.dumps(receipt, indent=2) + "\n"
    )
