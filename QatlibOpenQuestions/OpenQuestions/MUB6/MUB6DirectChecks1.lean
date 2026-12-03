module

public import QatlibOpenQuestions.OpenQuestions.MUB6.MUB6DirectPair

@[expose] public section

namespace Qatlib.MUB6Phase.Exact

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem checked_row_8 : RowPass 8 := by decide +kernel

theorem checked_row_9 : RowPass 9 := by decide +kernel

theorem checked_row_10 : RowPass 10 := by decide +kernel

theorem checked_row_11 : RowPass 11 := by decide +kernel

theorem checked_row_12 : RowPass 12 := by decide +kernel

theorem checked_row_13 : RowPass 13 := by decide +kernel

theorem checked_row_14 : RowPass 14 := by decide +kernel

theorem checked_row_15 : RowPass 15 := by decide +kernel

end Qatlib.MUB6Phase.Exact
