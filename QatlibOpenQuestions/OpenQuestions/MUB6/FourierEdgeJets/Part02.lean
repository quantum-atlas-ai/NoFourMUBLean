module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Data
import Lean.Util.CollectAxioms

/-! Exact checks of the original augmented Fourier equations in rows 8 through 11.
oq_supports: mub6
-/
public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace QatlibOpenQuestions.MUB6.FourierEdgeJets

/-- The phase velocity gives precisely the original right-hand side in row 8. -/
theorem lin08 : LinearCheck 8 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 8. -/
theorem quad08 : QuadCheck 8 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 9. -/
theorem lin09 : LinearCheck 9 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 9. -/
theorem quad09 : QuadCheck 9 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 10. -/
theorem lin10 : LinearCheck 10 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 10. -/
theorem quad10 : QuadCheck 10 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 11. -/
theorem lin11 : LinearCheck 11 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 11. -/
theorem quad11 : QuadCheck 11 := by decide +kernel

#print axioms lin08
#print axioms quad08
#print axioms lin09
#print axioms quad09
#print axioms lin10
#print axioms quad10
#print axioms lin11
#print axioms quad11
run_cmd do
  for decl in #[``lin08, ``quad08, ``lin09, ``quad09, ``lin10, ``quad10, ``lin11, ``quad11] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.FourierEdgeJets
