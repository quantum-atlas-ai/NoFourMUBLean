module

public import QatlibOpenQuestions.OpenQuestions.MUB6.MUB6DirectPair

@[expose] public section

namespace Qatlib.MUB6Phase.Exact

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem checked_row_0 : RowPass 0 := by decide +kernel

theorem checked_row_1 : RowPass 1 := by decide +kernel

theorem checked_row_2 : RowPass 2 := by decide +kernel

theorem checked_row_3 : RowPass 3 := by decide +kernel

theorem checked_row_4 : RowPass 4 := by decide +kernel

theorem checked_row_5 : RowPass 5 := by decide +kernel

theorem checked_row_6 : RowPass 6 := by decide +kernel

theorem checked_row_7 : RowPass 7 := by decide +kernel

end Qatlib.MUB6Phase.Exact
