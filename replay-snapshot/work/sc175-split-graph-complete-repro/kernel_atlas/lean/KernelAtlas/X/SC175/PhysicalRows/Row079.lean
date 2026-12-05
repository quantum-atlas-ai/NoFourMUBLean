import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row079

private def orth (j : Nat) : Nat := (if j < 140 then (if j < 81 then (if j < 48 then (if j < 20 then (if j = 15 then 0xf1f9d631452b7fc383a53e91b41bff3c3f6 else 0) else (if j < 39 then (if j = 20 then 0x7fbfffc12ce616d4e8a5f3ce3e5d0a4fd6f else 0) else (if j = 39 then 0x833ffe3957da15e5d4e0ead12d5d5448576 else 0))) else (if j < 73 then (if j < 50 then (if j = 48 then 0xe837d2ed81f6ceb4b7d1508b8e75723e3ff else 0) else (if j = 50 then 0x807ff53e0ddbcceea4bd5e0defad30e2d03 else 0)) else (if j < 74 then (if j = 73 then 0x727ff5618fdf125f24af53cf2e010dec580 else 0) else (if j = 74 then 0x7c0014cf4948d4e6e35b51f764cd714db69 else 0)))) else (if j < 129 then (if j < 98 then (if j < 87 then (if j = 81 then 0xa3801487a05a5215476353b67775ab2df0c else 0) else (if j = 87 then 0xebb20679552c7f43339d3452d543aa427ff else 0)) else (if j < 101 then (if j = 98 then 0xd43c84e129e893533ff845d3dffce64df90 else 0) else (if j = 101 then 0x763ffee10cd4d6c5492ad6529d2cd3661c8 else 0))) else (if j < 137 then (if j < 133 then (if j = 129 then 0xedb8146d2eea8c5527ff4f923fb537307ba else 0) else (if j = 133 then 0x900014dfb73993156fa1417ba6c13e3cf60 else 0)) else (if j < 138 then (if j = 137 then 0x8600144b91401007cb6b47b9e3d1a63ffab else 0) else (if j = 138 then 0xf4f0c445802dbff4cf883d1176afab37fc0 else 0))))) else (if j < 262 then (if j < 227 then (if j < 173 then (if j < 148 then (if j = 140 then 0x7c7fffe542d81104f518d64ced70c56b20c else 0) else (if j = 148 then 0xb280145be648d01527983ab6c70dac24ba9 else 0)) else (if j < 216 then (if j = 173 then 0xe5f0f565104b3ff3cb791ddb97376443b91 else 0) else (if j = 216 then 0xdeb924d13fe0ce34ebee418f5ffd5d4f76c else 0))) else (if j < 244 then (if j < 232 then (if j = 227 then 0x82bfff1921d797f584dcd7cf0f74f261d5c else 0) else (if j = 232 then 0x81bff549a3d94e7ef9006a88ee8d36d35a2 else 0)) else (if j < 257 then (if j = 244 then 0x797ff631adcc13adb8ef5bd2bde533d9555 else 0) else (if j = 257 then 0xd3b994795bf11333a3a845522d95374b7ff else 0)))) else (if j < 346 then (if j < 317 then (if j < 293 then (if j = 262 then 0x78fff5e9dadb137e5c7247969f8507ed4dc else 0) else (if j = 293 then 0x803ff5be62cc8d1d0ce962540fb550db08f else 0)) else (if j < 343 then (if j = 317 then 0xdaf5241178d8114517cb5e0f2ffd4949b29 else 0) else (if j = 343 then 0xeb7544456846bff3bf7f235627c37848f87 else 0))) else (if j < 363 then (if j < 362 then (if j = 346 then 0xdb39171151417ce29f722998f4c36d4bfff else 0) else (if j = 362 then 0xf16fc60543203f347bac4a4fe563ff3b794 else 0)) else (if j < 372 then (if j = 363 then 0x6b80147f7b2e5417679246bc43852b537ca else 0) else (if j = 372 then 0xd5f9f54909e8130483b64498bd71103e3ff else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 372 then (if j = 327 then 0x803fff7dff3862769d73d1d6b979ddb9c2c else 0) else (if j < 379 then (if j = 372 then 0x800018e9b03f6b48e22e8d5d56c27c8dd93 else 0) else (if j = 379 then 0x80001932d13359ba0df88da5c855a4741e5 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 79 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 79 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 79 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 79 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 79 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 79 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 79 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 79 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 79 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 79 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 79 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 79 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 79 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 79 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 79 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 79 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 79 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 79 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 79 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 79 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 79 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 79 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 79 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 79 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 79 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 79 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 79. -/
theorem checked : Rows 79 80 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row079

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
