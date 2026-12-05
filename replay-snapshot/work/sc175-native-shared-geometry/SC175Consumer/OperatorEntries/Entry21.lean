import SC175Consumer.OperatorEntries.Data
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.EntryOperator

/-- The published Taylor enclosure at row 2, column 1. -/
theorem entry21 : entry tabN (.inl 2) (.inl 1) = true := by
  decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.EntryOperator
