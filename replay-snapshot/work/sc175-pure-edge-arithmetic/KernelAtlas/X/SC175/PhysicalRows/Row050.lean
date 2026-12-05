import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row050

private def orth (j : Nat) : Nat := (if j < 189 then (if j < 116 then (if j < 60 then (if j < 24 then (if j < 23 then (if j = 18 then 0xd4fe8563ff2c126ff0d7293fa5c8ddfdd1c else 0) else (if j = 23 then 0xefb5c653e8337b32a55b2a7ff417ab6311c else 0)) else (if j < 30 then (if j = 24 then 0xd1bc356bd42f536fb8f03f7ff4dca7f0565 else 0) else (if j = 30 then 0xab801367ae5097a41bb742fd02f95072f4c else 0))) else (if j < 86 then (if j < 79 then (if j = 60 then 0xa980a4fbba3b95431bff28b9638d3a7d7b6 else 0) else (if j = 79 then 0x7ffff5e0defad30e2d0353e0ddbcceea4bd else 0)) else (if j < 96 then (if j = 86 then 0xe9f7872fd33df9725d3c44bc1423ff46d0b else 0) else (if j < 113 then (if j = 96 then 0x840014e38a5a18a3876b40b9e5010a60b94 else 0) else (if j = 113 then 0x78fffdb91b4ddbfdc510d01806ecbce8529 else 0))))) else (if j < 139 then (if j < 125 then (if j < 120 then (if j = 116 then 0x8c3ffe34875257be758af416b4b943e54bf else 0) else (if j = 120 then 0xe23d36b7ff21f9b3f136263ca54bb658535 else 0)) else (if j < 131 then (if j = 125 then 0xa0c0150f9d32d94417bc3d33c3ed0490790 else 0) else (if j = 131 then 0x80bff644faef134e48f442e36dfd0fd3ce3 else 0))) else (if j < 159 then (if j < 156 then (if j = 139 then 0x833ff540dce58dae69ca4a95cea91af18f0 else 0) else (if j = 156 then 0x7fbffdacab4aa03ea515f4cf64c939ef50e else 0)) else (if j < 161 then (if j = 159 then 0xd2f834cbdd4612ce012d49b5b5c11fffcf0 else 0) else (if j < 174 then (if j = 161 then 0x823ffd15185a574d7169d75b45d115d1d1e else 0) else (if j = 174 then 0xd63a5837ac2f73937176493ff50f7d39d36 else 0)))))) else (if j < 308 then (if j < 253 then (if j < 209 then (if j < 205 then (if j = 189 then 0x7cbff46cb1fece8ed99b55d97ee4dbf74a2 else 0) else (if j = 205 then 0xde38a37be73d922f7945553c049ce5ffce1 else 0)) else (if j < 218 then (if j = 209 then 0x83bffec091459bdee533f296853ce2f14d9 else 0) else (if j = 218 then 0xd576e46b7e4611ff954c533ff43d23d3d34 else 0))) else (if j < 272 then (if j < 254 then (if j = 253 then 0x763ff56880ffd36ee93741dbdf48b8ef0f6 else 0) else (if j = 254 then 0x9c41d4079e5f56430fbe387ff3a9485e376 else 0)) else (if j < 282 then (if j = 272 then 0xc5b6d5bb5b3bd45f4133463ff50517c557d else 0) else (if j < 284 then (if j = 282 then 0x7d3ffd64ed4fa18e64ccd6129618ccfdd34 else 0) else (if j = 284 then 0xf87cc46bef363e8345651abff3afa071d45 else 0))))) else (if j < 355 then (if j < 314 then (if j < 311 then (if j = 308 then 0xc976d55fde40558dd0ff4bf445ccd9ffd42 else 0) else (if j = 311 then 0xdab95807bb247953d12a297ff4eb7c4618d else 0)) else (if j < 335 then (if j = 314 then 0xdef8d487e23a8fffdd1d3cbff4cd26f48e3 else 0) else (if j = 335 then 0x7fbffcf8fc501b5ead26ec97e4891dd2947 else 0))) else (if j < 369 then (if j < 361 then (if j = 355 then 0x79bfdf289f351f2ee519f24df5fd02ffcd8 else 0) else (if j = 361 then 0x82c01507b559159227c430fd34d10653fe1 else 0)) else (if j < 380 then (if j = 369 then 0x857ff52cfaf54d5e65785e5ded8d22e987e else 0) else (if j < 396 then (if j = 380 then 0xddb2e78b9144b822316e4bfff4078d41140 else 0) else (if j = 396 then 0x7e3ff58cb1e8d0bf157935d81f28ffeb134 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 377 then (if j < 24 then (if j = 18 then 0x80001a65c16de126764082de28f1e37262b else 0) else (if j = 24 then 0x80001869d98e265681d07a1d496a0d76e02 else 0)) else (if j < 380 then (if j = 377 then 0x800015f6e19bdc9619e460281915ec6064c else 0) else (if j = 380 then 0x800015ee5474de9addbd74db49ad8f96628 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 50 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 50 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 50 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 50 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 50 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 50 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 50 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 50 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 50 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 50 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 50 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 50 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 50 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 50 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 50 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 50 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 50 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 50 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 50 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 50 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 50 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 50 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 50 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 50 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 50 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 50 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 50. -/
theorem checked : Rows 50 51 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row050

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
