import MUB6Joint.Mixed.ChartRows.Group00
import MUB6Joint.Mixed.ChartRows.Group01
import MUB6Joint.Mixed.ChartRows.Group02
import MUB6Joint.Mixed.ChartRows.Group03
import MUB6Joint.Mixed.ChartRows.Group04
import MUB6Joint.Mixed.ChartRows.Group05
import MUB6Joint.Mixed.ChartRows.Group06
import MUB6Joint.Mixed.ChartRows.Group07
import MUB6Joint.Mixed.ChartRows.Group08
import MUB6Joint.Mixed.ChartRows.Group09
import MUB6Joint.Mixed.ChartRows.Group10
import MUB6Joint.Mixed.ChartRows.Group11
import MUB6Joint.Mixed.ChartRows.Group12
import MUB6Joint.Mixed.ChartRows.Group13
import MUB6Joint.Mixed.ChartRows.Group14
import MUB6Joint.Mixed.ChartRows.Group15
import MUB6Joint.Mixed.ChartRows.Group16
import MUB6Joint.Mixed.ChartRows.Group17
import MUB6Joint.Mixed.ChartRows.Group18
import MUB6Joint.Mixed.ChartRows.Group19
import MUB6Joint.Mixed.ChartRows.Group20
import MUB6Joint.Mixed.ChartRows.Group21
import MUB6Joint.Mixed.ChartRows.Group22
import MUB6Joint.Mixed.ChartRows.Group23
import MUB6Joint.Mixed.ChartRows.Group24
import MUB6Joint.Mixed.FourierRows
import MUB6Joint.Mixed.Placed97FromRootChecks
import MUB6Joint.Mixed.AffineCertificate
import MUB6Joint.Mixed.SeedAnchor
import Mathlib.Data.List.Nodup
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
namespace MUB6Joint.MixedFourier.Checked97
open NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.Step2Topology Hadamard6
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibDev.OpenQuestions.MUB6

/-- Source parameter maps for all 97 checked phase enclosures, in the order of the release. -/
def charts : List SourceRow := [ChartRows.Group00.rows, ChartRows.Group01.rows, ChartRows.Group02.rows, ChartRows.Group03.rows, ChartRows.Group04.rows, ChartRows.Group05.rows, ChartRows.Group06.rows, ChartRows.Group07.rows, ChartRows.Group08.rows, ChartRows.Group09.rows, ChartRows.Group10.rows, ChartRows.Group11.rows, ChartRows.Group12.rows, ChartRows.Group13.rows, ChartRows.Group14.rows, ChartRows.Group15.rows, ChartRows.Group16.rows, ChartRows.Group17.rows, ChartRows.Group18.rows, ChartRows.Group19.rows, ChartRows.Group20.rows, ChartRows.Group21.rows, ChartRows.Group22.rows, ChartRows.Group23.rows, ChartRows.Group24.rows].flatten

/-- Every original chart carries the same complete checked witness as the enclosure table. -/
private theorem chart_entries00 : ChartRows.Group00.rows.map SourceRow.entry = Group00.records := rfl
private theorem chart_entries01 : ChartRows.Group01.rows.map SourceRow.entry = Group01.records := rfl
private theorem chart_entries02 : ChartRows.Group02.rows.map SourceRow.entry = Group02.records := rfl
private theorem chart_entries03 : ChartRows.Group03.rows.map SourceRow.entry = Group03.records := rfl
private theorem chart_entries04 : ChartRows.Group04.rows.map SourceRow.entry = Group04.records := rfl
private theorem chart_entries05 : ChartRows.Group05.rows.map SourceRow.entry = Group05.records := rfl
private theorem chart_entries06 : ChartRows.Group06.rows.map SourceRow.entry = Group06.records := rfl
private theorem chart_entries07 : ChartRows.Group07.rows.map SourceRow.entry = Group07.records := rfl
private theorem chart_entries08 : ChartRows.Group08.rows.map SourceRow.entry = Group08.records := rfl
private theorem chart_entries09 : ChartRows.Group09.rows.map SourceRow.entry = Group09.records := rfl
private theorem chart_entries10 : ChartRows.Group10.rows.map SourceRow.entry = Group10.records := rfl
private theorem chart_entries11 : ChartRows.Group11.rows.map SourceRow.entry = Group11.records := rfl
private theorem chart_entries12 : ChartRows.Group12.rows.map SourceRow.entry = Group12.records := rfl
private theorem chart_entries13 : ChartRows.Group13.rows.map SourceRow.entry = Group13.records := rfl
private theorem chart_entries14 : ChartRows.Group14.rows.map SourceRow.entry = Group14.records := rfl
private theorem chart_entries15 : ChartRows.Group15.rows.map SourceRow.entry = Group15.records := rfl
private theorem chart_entries16 : ChartRows.Group16.rows.map SourceRow.entry = Group16.records := rfl
private theorem chart_entries17 : ChartRows.Group17.rows.map SourceRow.entry = Group17.records := rfl
private theorem chart_entries18 : ChartRows.Group18.rows.map SourceRow.entry = Group18.records := rfl
private theorem chart_entries19 : ChartRows.Group19.rows.map SourceRow.entry = Group19.records := rfl
private theorem chart_entries20 : ChartRows.Group20.rows.map SourceRow.entry = Group20.records := rfl
private theorem chart_entries21 : ChartRows.Group21.rows.map SourceRow.entry = Group21.records := rfl
private theorem chart_entries22 : ChartRows.Group22.rows.map SourceRow.entry = Group22.records := rfl
private theorem chart_entries23 : ChartRows.Group23.rows.map SourceRow.entry = Group23.records := rfl
private theorem chart_entries24 : ChartRows.Group24.rows.map SourceRow.entry = Group24.records := rfl

theorem same_entries : charts.map SourceRow.entry = Whole.records := by
  unfold charts Whole.records
  rw [List.map_flatten]
  simp only [List.map_cons,List.map_nil,chart_entries00,chart_entries01,chart_entries02,chart_entries03,chart_entries04,chart_entries05,chart_entries06,chart_entries07,chart_entries08,chart_entries09,chart_entries10,chart_entries11,chart_entries12,chart_entries13,chart_entries14,chart_entries15,chart_entries16,chart_entries17,chart_entries18,chart_entries19,chart_entries20,chart_entries21,chart_entries22,chart_entries23,chart_entries24]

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

/-- The original index in the certified affine enclosure array. -/
private def originalIndex (i : Fin charts.length) : Fin Whole.records.length :=
  ⟨i.val, by simpa only [← same_entries, List.length_map] using i.isLt⟩

private theorem same_row (i : Fin charts.length) :
    (charts.get i).entry = Whole.records.get (originalIndex i) := by
  simp [originalIndex, ← same_entries, List.get_eq_getElem]

/-- The published SC175 root checks give local exclusion with this
row's original phase center, frame and radius. -/
theorem excludes_affine (roots : SourceTube.RootChecks) (i : Fin charts.length) : (charts.get i).AffineExclusion := by
  change (let s := (charts.get i).entry.2.val
          ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ),
            wnorm w ≤ (s.radius : ℝ) →
            frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ) →
            ¬ QuartetEdge (phaseMat Q))
  rw [same_row]
  exact SourceTube.Published.all_exclude roots (originalIndex i)

private noncomputable def installed (roots : SourceTube.RootChecks) (i : Fin charts.length) (c1 : (charts.get i).Matched) :
    Mixed.SeedBallCert := (charts.get i).ofAffine (excludes_affine roots i) c1

private theorem nonnegative (roots : SourceTube.RootChecks) (i : Fin charts.length) (c1 : (charts.get i).Matched) :
    0 ≤ (installed roots i c1).r := by
  change 0 ≤ ((charts.get i).entry.2.val.radius : ℝ)
  have checked := (charts.get i).entry.2.property
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact_mod_cast checked.2.1

/-- Install the real SC175 theorem in the 97 original slots and retain all other Stage C trees. -/
noncomputable def rows (roots : SourceTube.RootChecks) (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert) : Fin 2775 → Mixed.SeedBallCert :=
  atlasRows ids (fun i => installed roots i (c1 i)) other

/-- Looking up any of the 97 local proofs returns the original chart using the published SC175 exclusion. -/
theorem rows_at_fourier (roots : SourceTube.RootChecks) (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert) (i : Fin charts.length) :
    rows roots c1 other (ids i) = installed roots i (c1 i) :=
  atlasRows_hit ids distinct _ other i

/-- Global coverage consumes these 97 local proofs at their original indices on complete orthonormal bases. -/
theorem greatest (roots : SourceTube.RootChecks) (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (rows roots c1 other) Mixed.noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (rows roots c1 other) Mixed.noRecords E e))
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  let i : Fin charts.length := ⟨0, by rw [count]; decide⟩
  have radius : 0 ≤ (rows roots c1 other (ids i)).r := by
    rw [rows_at_fourier roots c1 other i]
    exact nonnegative roots i (c1 i)
  exact Mixed.greatest_from_seed (rows roots c1 other) E hs he (ids i) radius tao

#print axioms excludes_affine
#print axioms rows_at_fourier
#print axioms greatest
run_cmd do
  for decl in #[``same_entries, ``count, ``excludes_affine, ``rows_at_fourier, ``greatest] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier.Checked97
