import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row257
private def orth (j : Nat) : Nat := (if j < 311 then (if j < 280 then (if j < 272 then (if j = 264 then 0x1bb77625f1ded81ddc133cda0fe0c7ffcaf else 0) else (if j = 272 then 0x7f3ff503ad2591c66bc739bfa46d154c3c0 else 0)) else (if j < 284 then (if j = 280 then 0x20f5063deee1d12dd4764b922ffcf9e5123 else 0) else (if j < 296 then (if j = 284 then 0x7e032e013ad41d46f465e44f1ffd633f51e else 0) else (if j = 296 then 0x8d7ff5f4d72fbee4d3cc399544ffea2dfe6 else 0)))) else (if j < 328 then (if j < 313 then (if j = 311 then 0x69801ee560dd53f70c71eecddde13b351e0 else 0) else (if j < 314 then (if j = 313 then 0x7f7ff3d11d54fd6433bb18d68963794b737 else 0) else (if j = 314 then 0x8bbff41fcb340d472bbf3b3d05097729be4 else 0))) else (if j < 369 then (if j = 328 then 0x813ff5acb24dbf439fd20f1a77ab89423a2 else 0) else (if j < 396 then (if j = 369 then 0x3539244531e5904537d73f948df17233bff else 0) else (if j = 396 then 0x3c36655540c8d1053fe848d26ffd6854afe else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j < 379 then (if j = 355 then 0x803d6ca1b82f1eca3de8afd4586ac000721 else 0) else (if j = 379 then 0x800017e65b28e16b7615739808be6e84a04 else 0)) else (if j < 406 then (if j = 403 then 0x803ffb136ca0549514c16daeb615ab5eab5 else 0) else (if j = 406 then 0x8036f862d19cc01a560e689bd89206a2dec else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 257 orth unbiased (257 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 257 orth unbiased (257 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 257 orth unbiased (257 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 257 orth unbiased (257 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 257 orth unbiased (257 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 257 orth unbiased (257 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 257 orth unbiased (257 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 257 orth unbiased (257 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 257 orth unbiased (257 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 7 (fun d => checkPair 257 orth unbiased (257 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 257 pass both released edge tests. -/
theorem checked : Rows 257 258 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 7)] (by decide +kernel)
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
end Row257

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
