module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ENNReal.Basic

@[expose] public section

/-! Complete generic fragments; original names and quantified contracts are retained. -/
set_option autoImplicit false
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 100000
set_option maxRecDepth 8192

namespace Qatlib.ActualCareReceiptPriceCandidate
section
open scoped ENNReal
variable {K J : Type} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J] {N D : ℕ}

def publicFee (init pack discard active control : ℕ) : ℕ := init+pack+discard+active+control

end
end Qatlib.ActualCareReceiptPriceCandidate
