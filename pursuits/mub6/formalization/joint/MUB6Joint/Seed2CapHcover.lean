import NoFourMUBs.SeedAtlas.Seed
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed0002.Result
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoSourceData
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.Seed2CapHcover
open NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

/-- Zero-based source cap indices in their original JSON order. -/
def publishedCaps : Fin 24 → Cap := ![
    ⟨-285708769, -299181584, -157418731, 978264651, 5672915248617419, 16777216⟩,
    ⟨121372111, 799381883, 347375365, 615231075, 2370404928724113, 4194304⟩,
    ⟨601488180, 345506404, 681589771, -455185878, 5395568379903277, 8388608⟩,
    ⟨-902574895, -576730045, -73827172, -14562560, 2257979978526271, 4194304⟩,
    ⟨249039752, -732039788, -701317645, -251340438, 6313109913040619, 8388608⟩,
    ⟨-521751949, -18903983, 762415648, -546865091, 6702336641947371, 8388608⟩,
    ⟨-534224367, -532199234, -540488817, -540519791, 832294527530305, 1048576⟩,
    ⟨948935044, 331398538, -377517396, 9970530, 5228992532830623, 8388608⟩,
    ⟨592872798, 633992435, -196213887, -600813660, 6718279546973981, 8388608⟩,
    ⟨-508856212, 347513043, -487749236, -731657180, 1643011161710921, 2097152⟩,
    ⟨772408552, -589253269, -385977364, 245170536, 5401065928156007, 8388608⟩,
    ⟨-443602573, -218843177, 810585675, 501195360, 3962356404037977, 8388608⟩,
    ⟨-285499033, 726762674, -732222558, -84130540, 205616913013469, 262144⟩,
    ⟨-666491810, 752295040, 127297528, 355749468, 395668880156485, 524288⟩,
    ⟨340147725, 743976021, -475974184, 507118611, 1567557250508579, 2097152⟩,
    ⟨-11784624, -49453383, -16847417, -1072405313, 431540411261191, 524288⟩,
    ⟨422446097, -910796338, 379794358, 25827832, 7292224042122511, 8388608⟩,
    ⟨-126713866, 1039078848, 39140571, -235898844, 6671000592373953, 8388608⟩,
    ⟨-32936268, -645506688, 474511467, -714140525, 7030540531130995, 8388608⟩,
    ⟨-182334147, -86384200, -1040785073, 170235033, 3072717280829549, 4194304⟩,
    ⟨793168101, 274369067, 514694180, 428505991, 3097456266126099, 4194304⟩,
    ⟨130442793, -68267655, -633014310, -854715504, 3444351837479327, 4194304⟩,
    ⟨902946423, -225917244, 231481928, -482687039, 6202609105775443, 8388608⟩,
    ⟨-482575552, 711321116, 384310562, -516110457, 906374049617319, 1048576⟩]

theorem cap_binding : ∀ j : Fin 24, Generated.Seed0002.caps j = publishedCaps j := by
  decide +kernel

theorem radius_binding : SourceData.Seed2.radius = (3602879701896397/36028797018963968 : ℚ) := by
  decide +kernel

/-- Every point of the released Seed 2 boundary hits one cap at its original index. -/
theorem published_hcover (w : Fin 4 → ℝ) (hw : wnorm w = (SourceData.Seed2.radius : ℝ)) :
    ∃ j : Fin 24, (publishedCaps j).Hits (SourceData.Seed2.radius : ℝ) w := by
  have hr : 0 < (SourceData.Seed2.radius : ℝ) := (Rat.cast_pos (K := ℝ)).mpr SourceData.Seed2.radius_pos
  obtain ⟨j,hit⟩ := Generated.Seed0002.sphereCovered (w := w) hr (by simpa only [wnorm] using hw)
  exact ⟨j, (cap_binding j) ▸ hit⟩

#print axioms published_hcover
run_cmd do
  for n in [``cap_binding,``radius_binding,``published_hcover] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"
end MUB6Joint.Seed2CapHcover
