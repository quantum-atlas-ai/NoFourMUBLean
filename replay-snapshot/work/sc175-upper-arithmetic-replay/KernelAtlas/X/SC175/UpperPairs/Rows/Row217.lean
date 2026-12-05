import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row217
private def orth (j : Nat) : Nat := (if j < 320 then (if j < 257 then (if j < 242 then (if j = 227 then 0x11360f20e251bff3154bfa93e27fd85b8f3 else 0) else (if j < 249 then (if j = 242 then 0x23b82fb93d3b7ec450e8f20f947fff3953c else 0) else (if j = 249 then 0xbaece715b6184defd77edd5e35d79ffc9c else 0))) else (if j < 285 then (if j = 257 then 0x743ff2954581fca3976046d0242fde4a7d0 else 0) else (if j < 300 then (if j = 285 then 0x6efff38bca4fbbf3e95b89b922d3a23212a else 0) else (if j = 300 then 0x7cfff45788357bb609526b7724cfa73253e else 0)))) else (if j < 372 then (if j < 356 then (if j = 320 then 0x69bff3f7865ff9831d9e8bb7735b6d460ff else 0) else (if j < 363 then (if j = 356 then 0x8d001e018bc30c36698dda907e35934016e else 0) else (if j = 363 then 0xb78ee8521640c4ffcebfb096539d9e54c2 else 0))) else (if j < 376 then (if j = 372 then 0x7ebe91d50d763bf507a73d13e4d3ff33bcc else 0) else (if j < 399 then (if j = 376 then 0x7f3ff3efc844bb25c10a77785367b023d86 else 0) else (if j = 399 then 0x753ff3ab7948bbc5815e633aa40fa547505 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 399 then (if j < 365 then (if j = 249 then 0x800016055093a3f94252722117924371a3a else 0) else (if j = 365 then 0x800016222532aef83a8c606495ce6e8c623 else 0)) else (if j < 401 then (if j = 399 then 0x80001a75e96d1b96ce5b8b9bb7bdd18e61e else 0) else (if j = 401 then 0x803ff594b4f013a86ad476db84f2696df10 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 217 orth unbiased (217 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 217 orth unbiased (217 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 217 orth unbiased (217 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 217 orth unbiased (217 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 217 orth unbiased (217 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 217 orth unbiased (217 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 217 orth unbiased (217 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 217 orth unbiased (217 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 217 orth unbiased (217 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 217 orth unbiased (217 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 217 orth unbiased (217 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 15 (fun d => checkPair 217 orth unbiased (217 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 217 pass both released edge tests. -/
theorem checked : Rows 217 218 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 15)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window160
  · exact window176
end Row217

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
