import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row101
private def orth (j : Nat) : Nat := (if j < 221 then (if j < 139 then (if j < 130 then (if j < 125 then (if j = 103 then 0x8a3ffd0d966e0ebde90aed8e2631a9c6d18 else 0) else (if j < 126 then (if j = 125 then 0xebb24390f86e7d532fcb4f95728fff40fc6 else 0) else (if j = 126 then 0xe2341d4149473ff578edf48fc4778044d83 else 0))) else (if j < 132 then (if j < 131 then (if j = 130 then 0xd8783ec52d453ff34d3bf111635be45052b else 0) else (if j = 131 then 0x87bffe28feea09859dd1ff8ebde15e560ea else 0)) else (if j < 134 then (if j = 132 then 0x770014875d3ffd55d5395dfb550f7742511 else 0) else (if j = 134 then 0x8780132fa45a7be4515669bbb30bb544915 else 0)))) else (if j < 189 then (if j < 181 then (if j < 152 then (if j = 139 then 0x8cbffe194af34ba6291edb0cedea1b504ef else 0) else (if j = 152 then 0x74bffe99b75d436ee53fecd443854dff0df else 0)) else (if j < 183 then (if j = 181 then 0x793ffdb1586a49be655fded1f475d6e3ce4 else 0) else (if j = 183 then 0xe0763e9d3c407cc4e917db1123f7ff41980 else 0))) else (if j < 196 then (if j < 194 then (if j = 189 then 0x84bffdd940de0e661d65cc91ae45e148d1e else 0) else (if j = 194 then 0x7fbfbdb9d756492ef912ffcf45f930e28d5 else 0)) else (if j < 217 then (if j = 196 then 0x71c012d3a548fcd6611f443e237bed47924 else 0) else (if j = 217 then 0xe4338e7146397ff48d16f5d0d4c3c33c538 else 0))))) else (if j < 280 then (if j < 254 then (if j < 240 then (if j = 221 then 0x89bffd6e0a638edd28d7edd1b57137d6d3f else 0) else (if j < 253 then (if j = 240 then 0xcfb61d193450fff44533fd1223f7495b138 else 0) else (if j = 253 then 0x8b3ffe2d38db48c5ddcdeb4fcf2d3e3d159 else 0))) else (if j < 264 then (if j < 256 then (if j = 254 then 0xfbf41431632d7ff41fd7840de27f9a45fc1 else 0) else (if j = 256 then 0x7fbffdb5a3628e9dc10dd78fe4fdb1df537 else 0)) else (if j < 269 then (if j = 264 then 0xae40153baf30fec4e51a7835b4ffba15d74 else 0) else (if j = 269 then 0x82c014bf5b333ba6e9364b76a51fd63816b else 0)))) else (if j < 349 then (if j < 313 then (if j < 296 then (if j = 280 then 0xa5c014afc24bfc3488fe773ab36b8a27578 else 0) else (if j = 296 then 0xddb85f10e84dff73dd2feb96d387ff3fd06 else 0)) else (if j < 328 then (if j = 313 then 0xd8326d257140bfc4bd1affcf8573374c945 else 0) else (if j = 328 then 0xcc738cf93451bef44149ffd4f54b204f902 else 0))) else (if j < 361 then (if j < 352 then (if j = 349 then 0x833ffe2da05d4aded4fef04c2579b0decf4 else 0) else (if j = 352 then 0xe43a04451d61fe82afb75596320bff4bb98 else 0)) else (if j < 396 then (if j = 361 then 0xf5f042c937517e74b3bf5d8ea467a7387ff else 0) else (if j = 396 then 0x933fff1141f3c5c57175fa0b7f396e40d22 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 406 then (if j = 386 then 0x800014e582aeaa77a9fa5ede6936725da6a else 0) else (if j = 406 then 0x8038f98dcfb1001cbdda6c2a769ee25c9ae else 0))

private theorem window0 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 101 orth unbiased (101 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 3 (fun d => checkPair 101 orth unbiased (101 + (304 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 101 pass both released edge tests. -/
theorem checked : Rows 101 102 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window192
  · exact window208
  · exact window224
  · exact window240
  · exact window256
  · exact window272
  · exact window288
  · exact window304
end Row101

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
