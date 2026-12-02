module

import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12FullPhysical
import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementEntry
import Lean.Util.CollectAxioms

/-! Verify that the complete original-index proof supplies the M=12 premise of the Tao sieve. -/

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6

example : TaoRefined.PhysicalTwelve := TaoM12.all_originals_physical

run_cmd do
  for ax in ← Lean.collectAxioms ``TaoM12.all_originals_physical do
    unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
      throwError "unexpected axiom for the complete M=12 physical classification: {ax}"
