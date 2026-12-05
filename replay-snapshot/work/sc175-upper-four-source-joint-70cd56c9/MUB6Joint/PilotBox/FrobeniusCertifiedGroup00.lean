import MUB6Joint.PilotBox.FrobeniusCertifiedMatched2346
import MUB6Joint.PilotBox.FrobeniusCertifiedActual2569
import MUB6Joint.PilotBox.FrobeniusCertifiedActual2598
import MUB6Joint.PilotBox.FrobeniusCertifiedActual2634
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.FrobeniusCertifiedGroup00
open NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC Hadamard6
open MUB6Joint.MixedFourier.Pilot

private theorem matched2569 : MatchedChart 1 := by
  obtain ⟨q, a, ball⟩ := FrobeniusCertifiedActual2569.original
  have scalar := FrobeniusEnclosure.at2569
  exact MUB6Joint.SideSigns.Pilot.from_corrected 1 FrobeniusPhysicalBall2569.limits
    scalar.2.1 scalar.2.2 q a QuadraticFrameNorm.columns2569 ball

private theorem matched2598 : MatchedChart 2 := by
  obtain ⟨q, a, ball⟩ := FrobeniusCertifiedActual2598.original
  have scalar := FrobeniusEnclosure.at2598
  exact MUB6Joint.SideSigns.Pilot.from_corrected 2 FrobeniusPhysicalBall2598.limits
    scalar.2.1 scalar.2.2 q a QuadraticFrameNorm.columns2598 ball

private theorem matched2634 : MatchedChart 3 := by
  obtain ⟨q, a, ball⟩ := FrobeniusCertifiedActual2634.original
  have scalar := FrobeniusEnclosure.at2634
  exact MUB6Joint.SideSigns.Pilot.from_corrected 3 FrobeniusPhysicalBall2634.limits
    scalar.2.1 scalar.2.2 q a QuadraticFrameNorm.columns2634 ball

/-- Every Group00 row has its genuine matched chart at the released index. -/
theorem matched (i : Fin 4) : MatchedChart i := by
  fin_cases i
  · exact FrobeniusCertifiedMatched2346.matched
  · exact matched2569
  · exact matched2598
  · exact matched2634

/-- Each of the four released charts supplies its original local ball. -/
noncomputable def installed (sc175 : XExclusion (7/40)) (i : Fin 4) : Mixed.SeedBallCert :=
  seed i sc175 (matched i)

/-- The original SC175 exclusion transfers to each of the four original balls. -/
theorem excludes (sc175 : XExclusion (7/40)) (i : Fin 4) {K : Mat6}
    (within : (installed sc175 i).Ball K) : ¬ QuartetEdge K :=
  (installed sc175 i).excludes within

/-- The global atlas uses the checked balls at all four original indices. -/
theorem atlas_uses_original (sc175 : XExclusion (7/40))
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert) (i : Fin 4) :
    rows sc175 matched other (ids i) = installed sc175 i :=
  rows_at_fourier sc175 matched other i

#print axioms matched
#print axioms excludes
#print axioms atlas_uses_original
run_cmd do
  for decl in [``matched, ``excludes, ``atlas_uses_original] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusCertifiedGroup00
