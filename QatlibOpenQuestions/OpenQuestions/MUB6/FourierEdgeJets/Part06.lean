module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeJets.Data
import Lean.Util.CollectAxioms

/-! Exact checks of the original augmented Fourier equations in rows 24 through 27.
oq_supports: mub6
-/
public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace QatlibOpenQuestions.MUB6.FourierEdgeJets

/-- The phase velocity gives precisely the original right-hand side in row 24. -/
theorem lin24 : LinearCheck 24 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 24. -/
theorem quad24 : QuadCheck 24 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 25. -/
theorem lin25 : LinearCheck 25 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 25. -/
theorem quad25 : QuadCheck 25 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 26. -/
theorem lin26 : LinearCheck 26 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 26. -/
theorem quad26 : QuadCheck 26 := by decide +kernel

/-- The phase velocity gives precisely the original right-hand side in row 27. -/
theorem lin27 : LinearCheck 27 := by decide +kernel

/-- The polynomial predictor cancels the normalized second derivative in row 27. -/
theorem quad27 : QuadCheck 27 := by decide +kernel

#print axioms lin24
#print axioms quad24
#print axioms lin25
#print axioms quad25
#print axioms lin26
#print axioms quad26
#print axioms lin27
#print axioms quad27
run_cmd do
  for decl in #[``lin24, ``quad24, ``lin25, ``quad25, ``lin26, ``quad26, ``lin27, ``quad27] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.FourierEdgeJets
