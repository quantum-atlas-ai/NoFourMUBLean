import MUB6Joint.Mixed.FourierRows
import MUB6Joint.Mixed.Group00Charts
import MUB6Joint.Mixed.SeedAnchor
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.Pilot
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open NoFourMUBs.Step2 NoFourMUBs.Step2Topology
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibDev.OpenQuestions.MUB6

/-- Source positions of the original four enclosures. -/
def ids (i : Fin 4) : Fin 2775 := (Group00.records.get i).1

private theorem distinct : Function.Injective ids := by
  have h : ∀ i j : Fin 4, ids i = ids j → i = j := by decide +kernel
  exact fun _ _ => h _ _

/-- Insert the four Fourier charts and use the original Stage C certificate at each remaining position. -/
noncomputable def rows (x : XExclusion (7/40)) (c1 : ∀ i, MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert) : Fin 2775 → Mixed.SeedBallCert :=
  atlasRows ids (fun i => seed i x (c1 i)) other

/-- Looking up each pilot seed recovers its own Fourier proof. -/
theorem rows_at_fourier (x : XExclusion (7/40)) (c1 : ∀ i, MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert) (i : Fin 4) :
    rows x c1 other (ids i) = seed i x (c1 i) :=
  atlasRows_hit ids distinct _ other i

/-- The global maximum consumer accepts the atlas with the four Fourier seeds in their original positions. -/
theorem greatest (x : XExclusion (7/40)) (c1 : ∀ i, MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (rows x c1 other) Mixed.noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (rows x c1 other) Mixed.noRecords E e))
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  have radius : 0 ≤ (rows x c1 other (ids 0)).r := by
    rw [rows_at_fourier]
    exact (chart 0).origin_radius x (c1 0)
  exact Mixed.greatest_from_seed (rows x c1 other) E hs he (ids 0) radius tao

#print axioms greatest
run_cmd do
  for decl in #[``rows_at_fourier, ``greatest] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier.Pilot
