module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Data
import Lean.Util.CollectAxioms

/-! Exact checks of the original augmented Fourier equations in rows 16 through 19.
oq_supports: mub6
-/
public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace QatlibOpenQuestions.MUB6.FourierEdgeJets

/-- The phase velocity gives precisely the original right-hand side in row 16. -/
theorem lin16 : LinearCheck 16 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 16. -/
theorem quad16 : QuadCheck 16 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 17. -/
theorem lin17 : LinearCheck 17 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 17. -/
theorem quad17 : QuadCheck 17 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 18. -/
theorem lin18 : LinearCheck 18 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 18. -/
theorem quad18 : QuadCheck 18 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 19. -/
theorem lin19 : LinearCheck 19 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 19. -/
theorem quad19 : QuadCheck 19 := by decide +kernel

#print axioms lin16
#print axioms quad16
#print axioms lin17
#print axioms quad17
#print axioms lin18
#print axioms quad18
#print axioms lin19
#print axioms quad19
run_cmd do
  for decl in #[``lin16, ``quad16, ``lin17, ``quad17, ``lin18, ``quad18, ``lin19, ``quad19] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.FourierEdgeJets
