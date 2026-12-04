module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Part00
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Part01
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Part02
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Part03
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Part04
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Part05
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Part06
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Part07
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-! All original augmented equations are compatible with the exact first two Fourier jets.
oq_supports: mub6
-/
public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.FourierEdgeJets

/-- All 31 linearized equations agree with the specified chart. -/
theorem first : ∀ j, LinearCheck j := by
  intro j
  fin_cases j
  · exact lin00
  · exact lin01
  · exact lin02
  · exact lin03
  · exact lin04
  · exact lin05
  · exact lin06
  · exact lin07
  · exact lin08
  · exact lin09
  · exact lin10
  · exact lin11
  · exact lin12
  · exact lin13
  · exact lin14
  · exact lin15
  · exact lin16
  · exact lin17
  · exact lin18
  · exact lin19
  · exact lin20
  · exact lin21
  · exact lin22
  · exact lin23
  · exact lin24
  · exact lin25
  · exact lin26
  · exact lin27
  · exact lin28
  · exact lin29
  · exact lin30

/-- All 31 quadratic coefficients vanish along the original predictor. -/
theorem second : ∀ j, QuadCheck j := by
  intro j
  fin_cases j
  · exact quad00
  · exact quad01
  · exact quad02
  · exact quad03
  · exact quad04
  · exact quad05
  · exact quad06
  · exact quad07
  · exact quad08
  · exact quad09
  · exact quad10
  · exact quad11
  · exact quad12
  · exact quad13
  · exact quad14
  · exact quad15
  · exact quad16
  · exact quad17
  · exact quad18
  · exact quad19
  · exact quad20
  · exact quad21
  · exact quad22
  · exact quad23
  · exact quad24
  · exact quad25
  · exact quad26
  · exact quad27
  · exact quad28
  · exact quad29
  · exact quad30

#print axioms first
#print axioms second
run_cmd do
  for decl in #[``first, ``second] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.FourierEdgeJets
