import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row260
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 398 then (if j < 327 then (if j = 298 then 0x800016fe96ab60f5759166da26162fb0e4b else 0) else (if j < 342 then (if j = 327 then 0x803abb0f23599550e7266f1113d1eb957ff else 0) else (if j = 342 then 0x800014f1ddc1a767ad805dd6e67e3fb5668 else 0))) else (if j < 401 then (if j = 398 then 0x80332a72ba765e1bbc01b5d1b529bd872eb else 0) else (if j < 403 then (if j = 401 then 0x800015a0a1a0a69966b457d8e9363c92e40 else 0) else (if j = 403 then 0x80020c87ff5b11d156027e22a3e1a7bc250 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 260 orth unbiased (260 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 260 orth unbiased (260 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 260 orth unbiased (260 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 260 orth unbiased (260 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 260 orth unbiased (260 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 260 orth unbiased (260 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 260 orth unbiased (260 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 260 orth unbiased (260 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 260 orth unbiased (260 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 4 (fun d => checkPair 260 orth unbiased (260 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 260 pass both released edge tests. -/
theorem checked : Rows 260 261 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
end Row260

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
