import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row207

private def orth (j : Nat) : Nat := (if j < 194 then (if j < 116 then (if j < 54 then (if j < 30 then (if j < 24 then (if j = 18 then 0xddfc65547dffd0af3d573cca7d6d30e5e45 else 0) else (if j = 24 then 0xde3a34548aff107ffd5f4fc66dd8f7e1e68 else 0)) else (if j < 33 then (if j = 30 then 0x86c014950bf653a5476d5352df49124b376 else 0) else (if j = 33 then 0xa804bcacace062b5791fd9976ffd125bca5 else 0))) else (if j < 96 then (if j < 60 then (if j = 54 then 0x3177fdb7ff1ea456d420e2b8f7f0ce42514 else 0) else (if j = 60 then 0x8740b5d4caffd2e48b7133d56e252253fe1 else 0)) else (if j < 103 then (if j = 96 then 0x68413504e2ffd39583444a979d990d42bde else 0) else (if j < 113 then (if j = 103 then 0x18f2f523c30a9a76db6e2c7e04fcb65ebff else 0) else (if j = 113 then 0x5a40175d790cf746277f6250042fe12dbd5 else 0))))) else (if j < 152 then (if j < 126 then (if j < 125 then (if j = 116 then 0x53c017f55d36f6f3e763341b954f2b413f5 else 0) else (if j = 125 then 0x75c115ccabffd6f453613bd8be30cf563d2 else 0)) else (if j < 130 then (if j = 126 then 0x7bc01ec0dff5d2354127dd54bf3c684cdd5 else 0) else (if j = 130 then 0x95c01f28adf55b13612ce594efe83d6b538 else 0))) else (if j < 161 then (if j < 159 then (if j = 152 then 0x16351313ff331516cf6e3bf7c6b59d1f7ce else 0) else (if j = 159 then 0xf17564d11cffd04ee8f33d507fa8f4f8945 else 0)) else (if j < 181 then (if j = 161 then 0x4c436975862b702467545b1513236944fff else 0) else (if j < 183 then (if j = 181 then 0x19ee73c3a52ad877eb3f3bb6d525633e7ff else 0) else (if j = 183 then 0x7f001ef8c0f45204a966ce17bf3c0a665da else 0)))))) else (if j < 282 then (if j < 218 then (if j < 209 then (if j < 205 then (if j = 194 then 0x2437748bff1e5a95037d3278d8810c36ba4 else 0) else (if j = 205 then 0xf732e31d43ff4f7ffd0258cb0fd4d1fad3c else 0)) else (if j < 217 then (if j = 209 then 0x620016c52534bae51366385ac66f8333b87 else 0) else (if j = 217 then 0x76c01e90bdf815945d50e7587df45f5859f else 0))) else (if j < 240 then (if j < 221 then (if j = 218 then 0xeeb503391cff4c1ffd596803cfa125d6dbd else 0) else (if j = 221 then 0x147a443bd016d9a6739132bff608ab4f7cd else 0)) else (if j < 254 then (if j = 240 then 0x9d831ea4f1eadbb4acd5e8921ffcdb55d0d else 0) else (if j < 256 then (if j = 254 then 0x8500141539fe10e59f554d50cde16044bd4 else 0) else (if j = 256 then 0xb720343cb1dd6483b7d373ff440fd49ff1 else 0))))) else (if j < 314 then (if j < 308 then (if j < 296 then (if j = 282 then 0x6a0015e18f2976470f2e60d4167ba92eb3a else 0) else (if j = 296 then 0x90401e1869f31d748d4bd75a2fa4606651f else 0)) else (if j < 313 then (if j = 308 then 0xe5b6a478d3ffd30f80ff3bce5da4ddfd5f1 else 0) else (if j = 313 then 0x83c01ed10af595b4a4e8f8128e54dd48166 else 0))) else (if j < 349 then (if j < 328 then (if j = 314 then 0xeeb5340d37ffcb5f055150491e0d59e95ac else 0) else (if j = 328 then 0x96c01e78b3f71e0468d9fed4af411146cbf else 0)) else (if j < 352 then (if j = 349 then 0x15f3347fff161546c78526fda5953140ff1 else 0) else (if j < 361 then (if j = 352 then 0x954015d8d0f614548b7c3e54bf5d045b375 else 0) else (if j = 361 then 0x6f44b54d1ef6d2f58b2348160c016646fff else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 377 then (if j < 352 then (if j < 349 then (if j = 296 then 0x800014e5d56fa9484e8d716457b20c89dd8 else 0) else (if j = 349 then 0x800018de0f8edc272df2945de9f5d58dd48 else 0)) else (if j < 355 then (if j = 352 then 0x80001a66337de117b53f952607edcc84175 else 0) else (if j = 355 then 0x80001aaa895255cb096698a668715390987 else 0))) else (if j < 403 then (if j < 386 then (if j = 377 then 0x800016cab9a69928ad3e80e64a9d4e9b138 else 0) else (if j = 386 then 0x800017d533baa508b571951baa06028b942 else 0)) else (if j < 405 then (if j = 403 then 0x803ffa17fb5a19611a3c62160c119cb6d9e else 0) else (if j = 405 then 0x803c76b8e5b29f22cfffa492aab298431f4 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 207 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 207 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 207 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 207 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 207 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 207 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 207 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 207 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 207 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 207 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 207 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 207 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 207 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 207 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 207 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 207 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 207 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 207 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 207 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 207 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 207 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 207 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 207 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 207 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 207 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 207 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 207. -/
theorem checked : Rows 207 208 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row207

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
