import MUB6Joint.Mixed.Direct97WithTao
import MUB6Joint.CertifiedFirstSeed
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.Direct97
open NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.Step2Topology Hadamard6
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibDev.OpenQuestions.MUB6

/-- The 97 released Fourier charts leave the published first atlas index free. -/
theorem first_outside : (0 : Fin 2775) ∉ Set.range ids := by
  rintro ⟨i, at_zero⟩
  have absent : (0 : Fin 2775) ∉ Whole.records.map Prod.fst := by
    rw [Whole.identifiers]
    decide +kernel
  apply absent
  rw [← same_entries, List.map_map]
  exact List.mem_map.mpr ⟨charts.get i, List.get_mem charts i, at_zero⟩

/-- Supply the actual first certificate at zero and use the original residual atlas elsewhere. -/
noncomputable def firstAndRest
    (rest : (j : Fin 2775) → j ∉ Set.range ids → j ≠ 0 → SeedBallCert)
    (j : Fin 2775) (outside : j ∉ Set.range ids) : SeedBallCert :=
  if zero : j = 0 then MUB6Joint.CertifiedFirstSeed.certified else rest j outside zero

/-- Use all 97 SC175 rows and the physical first-ball certificate in one atlas. -/
noncomputable def rowsWithFirst (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
    (rest : (j : Fin 2775) → j ∉ Set.range ids → j ≠ 0 → SeedBallCert) :
    Fin 2775 → Mixed.SeedBallCert :=
  rows c1 (firstAndRest rest)

/-- The assembled atlas reads the original certificate at the first source index. -/
theorem certified_at_first (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
    (rest : (j : Fin 2775) → j ∉ Set.range ids → j ≠ 0 → SeedBallCert) :
    rowsWithFirst c1 rest 0 = Mixed.SeedBallCert.ofOriginal MUB6Joint.CertifiedFirstSeed.certified := by
  calc
    rowsWithFirst c1 rest 0 = Mixed.SeedBallCert.ofOriginal (firstAndRest rest 0 first_outside) :=
      atlasRows_miss ids _ (firstAndRest rest) 0 first_outside
    _ = Mixed.SeedBallCert.ofOriginal MUB6Joint.CertifiedFirstSeed.certified := by
      simp [firstAndRest]

/-- The global atlas consumes the original first ball, 97 SC175 rows, and the Tao orbit. -/
theorem greatest_with_first_and_tao (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
    (rest : (j : Fin 2775) → j ∉ Set.range ids → j ≠ 0 → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (rowsWithFirst c1 rest) Mixed.noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (rowsWithFirst c1 rest) Mixed.noRecords E e)) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 :=
  greatest_with_tao c1 (firstAndRest rest) E hs he

#print axioms certified_at_first
#print axioms greatest_with_first_and_tao
run_cmd do
  for decl in [``first_outside, ``certified_at_first, ``greatest_with_first_and_tao] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.Direct97
