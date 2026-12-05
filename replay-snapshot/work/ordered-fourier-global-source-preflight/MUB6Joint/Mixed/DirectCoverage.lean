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
import MUB6Joint.Mixed.Direct97
import MUB6Joint.Mixed.SeedAnchor
import Mathlib.Data.List.Nodup
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
namespace MUB6Joint.MixedFourier.DirectAtlas
open NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.Step2Topology Hadamard6
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibDev.OpenQuestions.MUB6

/-- Source parameter maps for all 97 checked phase enclosures, in the order of the release. -/
def charts : List SourceRow := [ChartRows.Group00.rows, ChartRows.Group01.rows, ChartRows.Group02.rows, ChartRows.Group03.rows, ChartRows.Group04.rows, ChartRows.Group05.rows, ChartRows.Group06.rows, ChartRows.Group07.rows, ChartRows.Group08.rows, ChartRows.Group09.rows, ChartRows.Group10.rows, ChartRows.Group11.rows, ChartRows.Group12.rows, ChartRows.Group13.rows, ChartRows.Group14.rows, ChartRows.Group15.rows, ChartRows.Group16.rows, ChartRows.Group17.rows, ChartRows.Group18.rows, ChartRows.Group19.rows, ChartRows.Group20.rows, ChartRows.Group21.rows, ChartRows.Group22.rows, ChartRows.Group23.rows, ChartRows.Group24.rows].flatten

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

open MUB6Joint.MixedFourier.SourceTube

/-- Install the proved affine exclusion on the matched chart at its original atlas index. -/
private noncomputable def installed (i : Fin charts.length) (c1 : (charts.get i).Matched) : Mixed.SeedBallCert := by
  let j : Fin Whole.records.length := ⟨i.val, by simpa only [← same_entries, List.length_map] using i.isLt⟩
  have tab : (charts.get i).entry = Whole.records.get j := by
    simp [← same_entries, List.get_eq_getElem, j]
  let a := charts.get i
  let s := a.entry.2.val
  let method : Mixed.LocalMethod (center s) (dirs s) s.radius s.normal
      ((s.frame.t : ℝ) / s.frame.den) ((s.frame.lam : ℝ) / s.frame.den) := by
    dsimp only [s, a]
    rw [tab]
    exact Mixed.LocalMethod.ofAffine (Complete.all_exclude j)
  exact seedWithMethod _ a.entry.2.property method (fun k => (a.theta k : ℝ))
    ((Rat.castHom ℝ).mapMatrix a.frame) a.orient a.nonsingular c1

private theorem origin (i : Fin charts.length) (c1 : (charts.get i).Matched) : 0 ≤ (installed i c1).r := by
  change 0 ≤ ((charts.get i).entry.2.val.radius:ℝ)
  have h := (charts.get i).entry.2.property
  simp only [Witness.check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact_mod_cast h.2.1

/-- Install the real SC175 theorem in the 97 original slots and retain all other Stage C trees. -/
noncomputable def rows (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert) : Fin 2775 → Mixed.SeedBallCert :=
  atlasRows ids (fun i => installed i (c1 i)) other

/-- Looking up any of the 97 local proofs returns the original chart using the published SC175 exclusion. -/
theorem rows_at_fourier (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert) (i : Fin charts.length) :
    rows c1 other (ids i) = installed i (c1 i) :=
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
    exact origin i (c1 i)
  exact Mixed.greatest_from_seed (rows c1 other) E hs he (ids i) radius tao

#print axioms greatest
run_cmd do
  for decl in #[``same_entries, ``count, ``rows_at_fourier, ``greatest] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier.DirectAtlas
