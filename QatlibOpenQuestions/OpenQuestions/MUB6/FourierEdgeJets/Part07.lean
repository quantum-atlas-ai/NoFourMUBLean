module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Data
import Lean.Util.CollectAxioms

/-! Exact checks of the original augmented Fourier equations in rows 28 through 30.
oq_supports: mub6
-/
public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace QatlibOpenQuestions.MUB6.FourierEdgeJets

/-- The phase velocity gives precisely the original right-hand side in row 28. -/
theorem lin28 : LinearCheck 28 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 28. -/
theorem quad28 : QuadCheck 28 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 29. -/
theorem lin29 : LinearCheck 29 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 29. -/
theorem quad29 : QuadCheck 29 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 30. -/
theorem lin30 : LinearCheck 30 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 30. -/
theorem quad30 : QuadCheck 30 := by decide +kernel

#print axioms lin28
#print axioms quad28
#print axioms lin29
#print axioms quad29
#print axioms lin30
#print axioms quad30
run_cmd do
  for decl in #[``lin28, ``quad28, ``lin29, ``quad29, ``lin30, ``quad30] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.FourierEdgeJets
