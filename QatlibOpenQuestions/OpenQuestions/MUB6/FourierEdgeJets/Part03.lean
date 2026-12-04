module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Data
import Lean.Util.CollectAxioms

/-! Exact checks of the original augmented Fourier equations in rows 12 through 15.
oq_supports: mub6
-/
public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace QatlibOpenQuestions.MUB6.FourierEdgeJets

/-- The phase velocity gives precisely the original right-hand side in row 12. -/
theorem lin12 : LinearCheck 12 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 12. -/
theorem quad12 : QuadCheck 12 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 13. -/
theorem lin13 : LinearCheck 13 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 13. -/
theorem quad13 : QuadCheck 13 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 14. -/
theorem lin14 : LinearCheck 14 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 14. -/
theorem quad14 : QuadCheck 14 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 15. -/
theorem lin15 : LinearCheck 15 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 15. -/
theorem quad15 : QuadCheck 15 := by decide +kernel

#print axioms lin12
#print axioms quad12
#print axioms lin13
#print axioms quad13
#print axioms lin14
#print axioms quad14
#print axioms lin15
#print axioms quad15
run_cmd do
  for decl in #[``lin12, ``quad12, ``lin13, ``quad13, ``lin14, ``quad14, ``lin15, ``quad15] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.FourierEdgeJets
