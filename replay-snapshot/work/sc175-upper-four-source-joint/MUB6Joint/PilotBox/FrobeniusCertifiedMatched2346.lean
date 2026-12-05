import MUB6Joint.PilotBox.FrobeniusCertifiedActual2346
import MUB6Joint.SideSigns.CorrectedCharts
import MUB6Joint.Mixed.Group00Coverage

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.FrobeniusCertifiedMatched2346
open NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC Hadamard6
open MUB6Joint.MixedFourier.Pilot
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The genuine closed-ball continuation supplies the required representative
condition for seed 2346 in its original atlas chart. -/
theorem matched : MatchedChart 0 := by
  obtain ⟨q,a,ball⟩ := FrobeniusCertifiedActual2346.original
  have scalar := FrobeniusEnclosure.at2346
  exact MUB6Joint.SideSigns.Pilot.from_corrected 0 FrobeniusPhysicalBall2346.limits
    scalar.2.1 scalar.2.2 q a QuadraticFrameNorm.columns2346 ball

/-- Install the checked chart at the source index of seed 2346. -/
noncomputable def installed (sc175 : XExclusion (7/40)) : Mixed.SeedBallCert :=
  seed 0 sc175 matched

/-- Given the published SC175 exclusion, the original seed 2346 ball
cannot contain a Hadamard which extends to a quartet. -/
theorem excludes (sc175 : XExclusion (7/40)) {K : Mat6} (within : (installed sc175).Ball K) :
    ¬ QuartetEdge K :=
  (installed sc175).excludes within

/-- Atlas lookup consumes the verified chart at its original index, with the
other three Group00 charts supplied at their own indices. -/
theorem atlas_uses_original (sc175 : XExclusion (7/40))
    (remaining : ∀ j : Fin 3, MatchedChart j.succ)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert) :
    rows sc175 (Fin.cases matched remaining) other (ids 0) = installed sc175 :=
  rows_at_fourier sc175 (Fin.cases matched remaining) other 0

#print axioms matched
#print axioms excludes
#print axioms atlas_uses_original
run_cmd do
  for decl in [``matched, ``excludes, ``atlas_uses_original] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusCertifiedMatched2346
