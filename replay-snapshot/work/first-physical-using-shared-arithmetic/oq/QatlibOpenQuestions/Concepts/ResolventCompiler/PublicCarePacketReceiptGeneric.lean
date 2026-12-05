module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ENNReal.Basic

@[expose] public section

/-! Complete generic fragments; original names and quantified contracts are retained. -/
set_option autoImplicit false
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192

namespace Qatlib.PublicCarePacketReceiptCandidate
section
open scoped ENNReal


structure Prices where
  setup : ℚ → ℕ
  refuse : ℕ
  init : ℕ
  pack : ℕ
  discard : ℕ
  active : ℕ
  control : ℕ
  bit : ℕ
  source : ℕ
  input : ℕ
  knownGate : ℕ

end
end Qatlib.PublicCarePacketReceiptCandidate
