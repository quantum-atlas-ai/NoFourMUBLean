"""Assemble the source charts at their published seed indices for the final mixed consumer."""
from pathlib import Path
import sys

output=Path(sys.argv[1])
names=[f"Group{i:02d}" for i in range(25)]
imports=[f"import MUB6Joint.Mixed.ChartRows.{g}" for g in names]
body="""import MUB6Joint.Mixed.FourierRows
import MUB6Joint.Mixed.Fourier97
import MUB6Joint.Mixed.SeedAnchor
import Mathlib.Data.List.Nodup
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
namespace MUB6Joint.MixedFourier.Released
open NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.Step2Topology Hadamard6
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibDev.OpenQuestions.MUB6

/-- Source parameter maps for all 97 checked phase enclosures, in the order of the release. -/
def charts : List SourceRow := [GROUPS].flatten

/-- Every original chart carries the same complete checked witness as the enclosure table. -/
theorem same_entries : charts.map SourceRow.entry = Whole.records := rfl

/-- There are exactly 97 published charts in this branch of the mixed proof. -/
theorem count : charts.length = 97 := by
  have h := congrArg List.length same_entries
  simpa only [List.length_map, Whole.count] using h

/-- The original atlas index associated to each of the 97 Fourier rows. -/
def ids (i : Fin charts.length) : Fin 2775 := (charts.get i).entry.1

private theorem distinct : Function.Injective ids := by
  let indices := (charts.map SourceRow.entry).map Prod.fst
  have incl : indices.Nodup := by
    dsimp only [indices]
    rw [same_entries, Whole.identifiers]
    decide +kernel
  let castIndex : Fin charts.length ≃ Fin indices.length := finCongr (by simp [indices])
  have at_index (i : Fin charts.length) : indices.get (castIndex i) = ids i := by
    simp [indices, castIndex, ids, List.get_eq_getElem]
  intro i j h
  apply castIndex.injective
  apply (List.nodup_iff_injective_get.mp incl)
  simpa only [at_index] using h

/-- Install the real SC175 theorem in the 97 original slots and retain all other Stage C trees. -/
noncomputable def rows (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert) : Fin 2775 → Mixed.SeedBallCert :=
  atlasRows ids (fun i => (charts.get i).install sc175 (c1 i)) other

/-- Looking up any of the 97 local proofs returns the original chart using the published SC175 exclusion. -/
theorem rows_at_fourier (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert) (i : Fin charts.length) :
    rows c1 other (ids i) = (charts.get i).install sc175 (c1 i) :=
  atlasRows_hit ids distinct _ other i

/-- Global coverage consumes these 97 local proofs at their original indices on complete orthonormal bases. -/
theorem greatest (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (rows c1 other) Mixed.noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (rows c1 other) Mixed.noRecords E e))
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  let i : Fin charts.length := ⟨0, by rw [count]; decide⟩
  have radius : 0 ≤ (rows c1 other (ids i)).r := by
    rw [rows_at_fourier]
    exact (charts.get i).origin_radius sc175 (c1 i)
  exact Mixed.greatest_from_seed (rows c1 other) E hs he (ids i) radius tao

#print axioms greatest
run_cmd do
  for decl in #[``same_entries, ``count, ``rows_at_fourier, ``greatest] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier.Released
"""
body=body.replace('GROUPS',', '.join('ChartRows.'+g+'.rows' for g in names))
output.write_text('\n'.join(imports)+'\n'+body)
