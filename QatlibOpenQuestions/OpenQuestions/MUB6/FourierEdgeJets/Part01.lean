module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Data
import Lean.Util.CollectAxioms

/-! Exact checks of the original augmented Fourier equations in rows 4 through 7.
oq_supports: mub6
-/
public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace QatlibOpenQuestions.MUB6.FourierEdgeJets

/-- The phase velocity gives precisely the original right-hand side in row 4. -/
theorem lin04 : LinearCheck 4 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 4. -/
theorem quad04 : QuadCheck 4 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 5. -/
theorem lin05 : LinearCheck 5 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 5. -/
theorem quad05 : QuadCheck 5 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 6. -/
theorem lin06 : LinearCheck 6 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 6. -/
theorem quad06 : QuadCheck 6 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 7. -/
theorem lin07 : LinearCheck 7 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 7. -/
theorem quad07 : QuadCheck 7 := by decide +kernel

#print axioms lin04
#print axioms quad04
#print axioms lin05
#print axioms quad05
#print axioms lin06
#print axioms quad06
#print axioms lin07
#print axioms quad07
run_cmd do
  for decl in #[``lin04, ``quad04, ``lin05, ``quad05, ``lin06, ``quad06, ``lin07, ``quad07] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.FourierEdgeJets
