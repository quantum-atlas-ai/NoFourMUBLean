import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row249
private def orth (j : Nat) : Nat := (if j < 313 then (if j < 269 then (if j = 264 then 0x8100152f994a93df00f443f5b5591afb537 else 0) else (if j < 280 then (if j = 269 then 0x6580162f5f43150fd8c32bfaa5e511e6982 else 0) else (if j = 280 then 0x7c80158b7e5bcf5fccc9433c13b94fe8d53 else 0))) else (if j < 328 then (if j = 313 then 0xfcadae9d063dda6ffcb6fa8d4504d9f5d52 else 0) else (if j < 335 then (if j = 328 then 0xf0f05ec8ff42949ffcfdfe14f46cd6ea11f else 0) else (if j = 335 then 0x1b3a76c3784d7ff1b13835bb8227dc62584 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 377 then (if j < 331 then (if j = 296 then 0x800015117f95ec65caad6254d932b68361a else 0) else (if j < 355 then (if j = 331 then 0x80001802916294db55c389df96558699261 else 0) else (if j = 355 then 0x80001825d76cd8eb3a1177d0b9c59cb5235 else 0))) else (if j < 387 then (if j = 377 then 0x80001715f78cd84a59f77a1309e593a5e46 else 0) else (if j < 402 then (if j = 387 then 0x800015ed5b8ba03a3e6a6dd2ca4562ae671 else 0) else (if j = 402 then 0x800016c7066048bbfe3f91a2c591489ca70 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 249 orth unbiased (249 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 249 orth unbiased (249 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 249 orth unbiased (249 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 249 orth unbiased (249 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 249 orth unbiased (249 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 249 orth unbiased (249 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 249 orth unbiased (249 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 249 orth unbiased (249 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 249 orth unbiased (249 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 15 (fun d => checkPair 249 orth unbiased (249 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 249 pass both released edge tests. -/
theorem checked : Rows 249 250 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 15)] (by decide +kernel)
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
end Row249

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
