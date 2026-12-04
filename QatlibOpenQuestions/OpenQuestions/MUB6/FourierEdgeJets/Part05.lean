module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Data
import Lean.Util.CollectAxioms

/-! Exact checks of the original augmented Fourier equations in rows 20 through 23.
oq_supports: mub6
-/
public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace QatlibOpenQuestions.MUB6.FourierEdgeJets

/-- The phase velocity gives precisely the original right-hand side in row 20. -/
theorem lin20 : LinearCheck 20 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 20. -/
theorem quad20 : QuadCheck 20 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 21. -/
theorem lin21 : LinearCheck 21 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 21. -/
theorem quad21 : QuadCheck 21 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 22. -/
theorem lin22 : LinearCheck 22 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 22. -/
theorem quad22 : QuadCheck 22 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 23. -/
theorem lin23 : LinearCheck 23 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 23. -/
theorem quad23 : QuadCheck 23 := by decide +kernel

#print axioms lin20
#print axioms quad20
#print axioms lin21
#print axioms quad21
#print axioms lin22
#print axioms quad22
#print axioms lin23
#print axioms quad23
run_cmd do
  for decl in #[``lin20, ``quad20, ``lin21, ``quad21, ``lin22, ``quad22, ``lin23, ``quad23] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.FourierEdgeJets
