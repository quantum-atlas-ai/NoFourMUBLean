module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoUnbiasedTerminal
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.Adapter24From9600
import Lean.Util.CollectAxioms

@[expose] public section
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoRefined
theorem first_actual_physical_spot :
    TaoBoxes.Excluded (fun i => TaoBoxes.middle level24.m (originalDigit level24 313376 i) -
      (TaoM12.sourceExponent (col 129806658) i : ℝ)/3) (1/(2*(level24.m : ℝ))) := by
  have h := match_of_record (s := level24) (n := 313376) (r := 129806658) (by decide +kernel) (by decide +kernel)
  have cell := Adapter24From9600.supply (key 129806658) (by decide +kernel) (by decide +kernel)
  exact original_box_excluded_of_cell (by decide) cell h.2

#print axioms first_actual_physical_spot
#print axioms phases_of_vector
#print axioms cube_to_terminal
#print axioms vector_to_terminal
end QatlibOpenQuestions.MUB6.TaoRefined
