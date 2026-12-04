module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Data
import Lean.Util.CollectAxioms

/-! Exact checks of the original augmented Fourier equations in rows 0 through 3.
oq_supports: mub6
-/
public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace QatlibOpenQuestions.MUB6.FourierEdgeJets

/-- The phase velocity gives precisely the original right-hand side in row 0. -/
theorem lin00 : LinearCheck 0 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 0. -/
theorem quad00 : QuadCheck 0 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 1. -/
theorem lin01 : LinearCheck 1 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 1. -/
theorem quad01 : QuadCheck 1 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 2. -/
theorem lin02 : LinearCheck 2 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 2. -/
theorem quad02 : QuadCheck 2 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 3. -/
theorem lin03 : LinearCheck 3 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 3. -/
theorem quad03 : QuadCheck 3 := by decide +kernel

#print axioms lin00
#print axioms quad00
#print axioms lin01
#print axioms quad01
#print axioms lin02
#print axioms quad02
#print axioms lin03
#print axioms quad03
run_cmd do
  for decl in #[``lin00, ``quad00, ``lin01, ``quad01, ``lin02, ``quad02, ``lin03, ``quad03] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.FourierEdgeJets
