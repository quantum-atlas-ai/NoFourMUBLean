import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row275

private def orth (j : Nat) : Nat := (if j < 190 then (if j < 99 then (if j < 31 then (if j < 16 then (if j < 14 then (if j = 0 then 0x96401ddd2ce297a4c128bd55bda9e2608e2 else 0) else (if j = 14 then 0xab0013817c76f6f2a3b25016d2f3e953362 else 0)) else (if j < 25 then (if j = 16 then 0x1ab10e3d3f5650cffcceeb882575c1dd93b else 0) else (if j = 25 then 0xa8023f8d1d5d76f41118d4550407ff4b932 else 0))) else (if j < 58 then (if j < 43 then (if j = 31 then 0xc8fff437f75b36a29d7e9e3ae2af003e936 else 0) else (if j = 43 then 0xaad9e85ad58d03f9467ffcae51122e1168 else 0)) else (if j < 78 then (if j = 58 then 0xb100a125806fb8b3fbf0478fa4b7ff3c3cc else 0) else (if j < 84 then (if j = 78 then 0xda7ff3dfdd53f79489436cff433b3046942 else 0) else (if j = 84 then 0x6b401e8502eecfa3fda9f851cdf91d628de else 0))))) else (if j < 150 then (if j < 128 then (if j < 109 then (if j = 99 then 0xe7bbf1e3f956fac4b15c4bfff253ef52905 else 0) else (if j = 109 then 0x14305e357f4b53effc8aeac4d6c57ad9d77 else 0)) else (if j < 144 then (if j = 128 then 0x84c01e50e7e9d7743559da567c59d26f08c else 0) else (if j = 144 then 0xeef6733fff3f7936850042fcf367d13cd88 else 0))) else (if j < 163 then (if j < 162 then (if j = 150 then 0x88c01ea54e593ab4dcc3f81114bf6c4b547 else 0) else (if j = 162 then 0xdbba8367ff50b9446938733b7267a53b553 else 0)) else (if j < 166 then (if j = 163 then 0x91c01e75096a3823a946e857d3c77c5d500 else 0) else (if j < 169 then (if j = 166 then 0x1cab636e4867801e0fba7092a34977e1347 else 0) else (if j = 169 then 0xa5c17351725a7693abff6f58b23fd043b4a else 0)))))) else (if j < 289 then (if j < 229 then (if j < 208 then (if j < 204 then (if j = 190 then 0x14ad1dcd8b4ecf7ffcd2fc8a96513cdd520 else 0) else (if j = 204 then 0xa40012f5957036240b8a51d0f4fba04df95 else 0)) else (if j < 213 then (if j = 208 then 0xf13ab497ff23fa46311d603564d3bd221b1 else 0) else (if j = 213 then 0x30b23005b59a8c8eaf6d6acbf46daccf394 else 0))) else (if j < 245 then (if j < 235 then (if j = 229 then 0x7a801e2d33e0110419acd6930f350a59938 else 0) else (if j = 235 then 0xc08752a1658f74634f9c3216449bff4bf7f else 0)) else (if j < 251 then (if j = 245 then 0x8a401f71625436835935d94f9437e25954e else 0) else (if j < 287 then (if j = 251 then 0x70401e10b8d555d445ffe31a3d38fd688e4 else 0) else (if j = 287 then 0xa1801f01624ef7c42d1cf253c59f704b8f4 else 0))))) else (if j < 325 then (if j < 302 then (if j < 299 then (if j = 289 then 0x17712e7d3c5d4b9ffcf9e88ff3d58bf111a else 0) else (if j = 299 then 0xdeace41ad4e0acffcdff991f4f4edf3105 else 0)) else (if j < 309 then (if j = 302 then 0x8e801de979ed52e4b0fec34edee9c959d1d else 0) else (if j = 309 then 0x13eee4aa535b001d2fcb6c13f39d6cee306 else 0))) else (if j < 336 then (if j < 333 then (if j = 325 then 0x1275ae95355b50affcb0ebca04b591e8153 else 0) else (if j = 333 then 0x81823e111059bc043d38ffd444af3e56cf8 else 0)) else (if j < 339 then (if j = 336 then 0xa1c01fbd7d40f6945d11dd4f6573e54613c else 0) else (if j < 384 then (if j = 339 then 0x8c001eb513f695235540d5906e31f763096 else 0) else (if j = 384 then 0xc14503f14e9373a25b98345c4323ff55b4f else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 339 then (if j = 162 then 0x8000168dbca05ef8661876db881d9ba3e3d else 0) else (if j < 392 then (if j = 339 then 0x800017b2996cd6a79a797a20e6518996e91 else 0) else (if j = 392 then 0x80001acd3c8018d6bed48fda38d57d8fa2f else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 275 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 275 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 275 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 275 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 275 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 275 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 275 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 275 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 275 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 275 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 275 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 275 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 275 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 275 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 275 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 275 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 275 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 275 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 275 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 275 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 275 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 275 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 275 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 275 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 275 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 275 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 275. -/
theorem checked : Rows 275 276 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row275

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
