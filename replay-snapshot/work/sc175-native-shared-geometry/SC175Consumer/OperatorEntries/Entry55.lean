import SC175Consumer.OperatorEntries.Data
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.EntryOperator

/-- The published Taylor enclosure at row 5, column 5. -/
theorem entry55 : entry tabN (.inr 2) (.inr 2) = true := by
  decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.EntryOperator
