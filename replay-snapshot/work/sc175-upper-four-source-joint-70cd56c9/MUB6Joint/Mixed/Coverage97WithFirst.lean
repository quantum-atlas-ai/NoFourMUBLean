import MUB6Joint.Mixed.Coverage97FromRootChecks
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2 NoFourMUBs.Step2Topology
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibDev.OpenQuestions.MUB6

/-- The initial published seed is outside the Fourier replacement indices. -/
theorem zero_outside : (0 : Fin 2775) ∉ Set.range ids := by
  rintro ⟨i, eq⟩
  have at_index : (0 : Fin 2775) ∈ (charts.map SourceRow.entry).map Prod.fst := by
    rw [← eq]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.get_mem charts i, rfl⟩, rfl⟩
  have no_zero : (0 : Fin 2775) ∉ Whole.records.map Prod.fst := by
    rw [Whole.identifiers]
    decide +kernel
  rw [same_entries] at at_index
  exact no_zero at_index

/-- Supply the original first seed and keep other non-Fourier certificates at
their original indices. -/
noncomputable def with_first (first : SeedBallCert)
    (tail : (j : Fin 2775) → j ∉ Set.range ids → j ≠ 0 → SeedBallCert)
    (j : Fin 2775) (miss : j ∉ Set.range ids) : SeedBallCert :=
  if h : j = 0 then first else tail j miss h

/-- The same atlas using the 97 published SC175 exclusions reads the first
original certificate at position zero. -/
theorem rows_zero (roots : SourceTube.RootChecks) (c1 : ∀ i, (charts.get i).Matched)
    (first : SeedBallCert) (tail : (j : Fin 2775) → j ∉ Set.range ids → j ≠ 0 → SeedBallCert) :
    rows roots c1 (with_first first tail) 0 = Mixed.SeedBallCert.ofOriginal first := by
  unfold rows
  exact (atlasRows_miss _ _ _ 0 zero_outside).trans (by simp [with_first])

/-- The generated atlas with 97 physical exclusions can use the initial
certificate as the anchor for the topology of the global coverage argument. -/
theorem greatest_anchored (roots : SourceTube.RootChecks) (c1 : ∀ i, (charts.get i).Matched)
    (first : SeedBallCert) (radius : 0 ≤ first.r)
    (tail : (j : Fin 2775) → j ∉ Set.range ids → j ≠ 0 → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (rows roots c1 (with_first first tail)) Mixed.noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (rows roots c1 (with_first first tail)) Mixed.noRecords E e))
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  exact Mixed.greatest_from_seed (rows roots c1 (with_first first tail)) E hs he 0
    ((rows_zero roots c1 first tail).symm ▸ radius) tao

#print axioms rows_zero
#print axioms greatest_anchored
run_cmd do
  for decl in [``zero_outside, ``rows_zero, ``greatest_anchored] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97
