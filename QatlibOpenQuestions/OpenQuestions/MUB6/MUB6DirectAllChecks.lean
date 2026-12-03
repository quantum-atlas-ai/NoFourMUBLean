module

public import QatlibOpenQuestions.OpenQuestions.MUB6.MUB6DirectChecks0
public import QatlibOpenQuestions.OpenQuestions.MUB6.MUB6DirectChecks1
public import QatlibOpenQuestions.OpenQuestions.MUB6.MUB6DirectChecks2
public import QatlibOpenQuestions.OpenQuestions.MUB6.MUB6DirectChecks3
public import QatlibOpenQuestions.OpenQuestions.MUB6.MUB6DirectChecks4
public import QatlibOpenQuestions.OpenQuestions.MUB6.MUB6DirectChecks5

@[expose] public section

namespace Qatlib.MUB6Phase.Exact

/-- Every ordered representative a<=b, INCLUDING repeated labels, was actually checked. -/
theorem all_rows (a : Fin 48) : RowPass a := by
  fin_cases a
  · exact checked_row_0
  · exact checked_row_1
  · exact checked_row_2
  · exact checked_row_3
  · exact checked_row_4
  · exact checked_row_5
  · exact checked_row_6
  · exact checked_row_7
  · exact checked_row_8
  · exact checked_row_9
  · exact checked_row_10
  · exact checked_row_11
  · exact checked_row_12
  · exact checked_row_13
  · exact checked_row_14
  · exact checked_row_15
  · exact checked_row_16
  · exact checked_row_17
  · exact checked_row_18
  · exact checked_row_19
  · exact checked_row_20
  · exact checked_row_21
  · exact checked_row_22
  · exact checked_row_23
  · exact checked_row_24
  · exact checked_row_25
  · exact checked_row_26
  · exact checked_row_27
  · exact checked_row_28
  · exact checked_row_29
  · exact checked_row_30
  · exact checked_row_31
  · exact checked_row_32
  · exact checked_row_33
  · exact checked_row_34
  · exact checked_row_35
  · exact checked_row_36
  · exact checked_row_37
  · exact checked_row_38
  · exact checked_row_39
  · exact checked_row_40
  · exact checked_row_41
  · exact checked_row_42
  · exact checked_row_43
  · exact checked_row_44
  · exact checked_row_45
  · exact checked_row_46
  · exact checked_row_47

end Qatlib.MUB6Phase.Exact
