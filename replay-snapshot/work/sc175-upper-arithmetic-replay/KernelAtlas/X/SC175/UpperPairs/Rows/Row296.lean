import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row296
private def orth (j : Nat) : Nat := (if j < 372 then (if j = 300 then 0x89bff5b73f2b7dc6d91553b656b3882e161 else 0) else (if j < 403 then (if j = 372 then 0x7cbed31d3b4e3c1417ff5913533bff3b3af else 0) else (if j = 403 then 0x46da6acebbc11fc00591c78c88ae209cd5c else 0)))
private def unbiased (j : Nat) : Nat := (if j < 390 then (if j < 365 then (if j < 356 then (if j = 317 then 0x8000172e30b9d8ca29085adf7ade077c5f0 else 0) else (if j < 363 then (if j = 356 then 0x800015ba506923b9d5ee4b1f9696968b673 else 0) else (if j = 363 then 0x8000154a3c8e68c5266340dcf8ded45f2a6 else 0))) else (if j < 386 then (if j = 365 then 0x8000169e2c4929b82e6458e356a65186656 else 0) else (if j < 389 then (if j = 386 then 0x80001881b4b25ec73da88265a711cc75239 else 0) else (if j = 389 then 0x803ff7a53624347b323e3d531b8f6423307 else 0)))) else (if j < 401 then (if j < 392 then (if j = 390 then 0x803ff6fdd2a6288681ae8e993ae6614d9e3 else 0) else (if j < 393 then (if j = 392 then 0x803ffb01686f8d79fac4552d06f2da599e0 else 0) else (if j = 393 then 0x803ff839e564ef34fe48925b1bce26539a0 else 0))) else (if j < 406 then (if j = 401 then 0x803ff6f17cca4fe98a3f68955636b6736f9 else 0) else (if j < 407 then (if j = 406 then 0x803ca6d575ffcbb979be425deffe2c431e2 else 0) else (if j = 407 then 0x80001912937398bba0e79a9f6711a765e9c else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 296 orth unbiased (296 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 296 orth unbiased (296 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 296 orth unbiased (296 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 296 orth unbiased (296 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 296 orth unbiased (296 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 296 orth unbiased (296 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 296 orth unbiased (296 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 296 pass both released edge tests. -/
theorem checked : Rows 296 297 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
end Row296

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
