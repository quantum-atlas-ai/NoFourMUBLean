import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row343

private def orth (j : Nat) : Nat := (if j < 205 then (if j < 120 then (if j < 79 then (if j < 23 then (if j < 18 then (if j = 11 then 0xfeb29fbcc5e88d7419cdf3d41ffce1488ee else 0) else (if j = 18 then 0x8940cee92f45d16ffcecfa4915d5afdb0f5 else 0)) else (if j < 24 then (if j = 23 then 0x66c01fa9125037537972e653040bd15d0ef else 0) else (if j = 24 then 0x82401eb94a4cd34f1cdaea4b659993dd534 else 0))) else (if j < 86 then (if j < 85 then (if j = 79 then 0x14f54235627c37848f874456846bff3bf7f else 0) else (if j = 85 then 0xffaf8f0073d552345240ffd95e3098604c7 else 0)) else (if j < 103 then (if j = 86 then 0x69c19fdcdd5776449146d856a3ffff4d103 else 0) else (if j = 103 then 0x52c0b10bff51f85541a3593d528ffe548d5 else 0)))) else (if j < 174 then (if j < 152 then (if j < 135 then (if j = 120 then 0x86c01f64e55139944555f55544bfa44f4c6 else 0) else (if j = 135 then 0xf5b4affce3ff0ea3a94de8512fe9935147b else 0)) else (if j < 159 then (if j = 152 then 0x7040143bec39f4f571757c34f44f6c281a3 else 0) else (if j = 159 then 0x7e401eb8d3574e6fc54bee101481c4ea8ba else 0))) else (if j < 189 then (if j < 181 then (if j = 174 then 0x7bc01f811c4cb4e53936db95654bc045516 else 0) else (if j = 181 then 0x76c0139bcc4fb3e459bc877653c7563f539 else 0)) else (if j < 194 then (if j = 189 then 0x167cb2a91d59fc2447ff6ad5b2df8434fec else 0) else (if j = 194 then 0x54c07307c8283867118d53785463ff3bd28 else 0))))) else (if j < 284 then (if j < 253 then (if j < 221 then (if j < 215 then (if j = 205 then 0x6ec01e2cd655d26f115fcf1034edf0ed4e1 else 0) else (if j = 215 then 0xefecee60efe60eb49dcfffd2fdd1175fcc7 else 0)) else (if j < 248 then (if j = 221 then 0x52c4422bff4636c5f1775eb86313f13e950 else 0) else (if j = 248 then 0xe7b8bfdcb5fc963444eede171e0a275b401 else 0))) else (if j < 272 then (if j < 256 then (if j = 253 then 0xb3b536d016b7bb2f3ff5f1c417fe840379 else 0) else (if j = 256 then 0x6a40e253ff4c7775317972fba2ef8c3f537 else 0)) else (if j < 278 then (if j = 272 then 0x75801eb91046167fc4d3e3c546ae01cb544 else 0) else (if j = 278 then 0xfd37fffc7ff31394057cfad87e194c6442b else 0)))) else (if j < 314 then (if j < 308 then (if j < 307 then (if j = 284 then 0x7c401ea4c761b9441172f3d773eb64620d4 else 0) else (if j = 307 then 0xf5330fb8b8ffd392a579f3539e5d9c6f809 else 0)) else (if j < 311 then (if j = 308 then 0x87401f3963488e4f58f3ec50a4614bf8501 else 0) else (if j = 311 then 0x7a801f412647f9d51908f310d5279b4652a else 0))) else (if j < 349 then (if j < 341 then (if j = 314 then 0x6cc01f00fd4313bfd107de87b5b629e14f0 else 0) else (if j = 341 then 0x5781b373ff2db7969d4e613573fbee249a7 else 0)) else (if j < 380 then (if j = 349 then 0x5f4012ebc54376f639765b3c23ab9a49d26 else 0) else (if j = 380 then 0x5b01bfbd344a74b4dd32ced1748fff4b95e else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 396 then (if j < 386 then (if j < 380 then (if j = 379 then 0x80001ad6fa1466ba3d06832548a20e6adbf else 0) else (if j = 380 then 0x8000152ec0811e9925bf802748b156939bc else 0)) else (if j < 391 then (if j = 386 then 0x8000178d0faf1e0a31e57d1d88a18ca31f4 else 0) else (if j = 391 then 0x80001b25b60b7b1769c991d716122696a45 else 0))) else (if j < 401 then (if j < 400 then (if j = 396 then 0x80001ad250a4d0c931119d63a8b95696574 else 0) else (if j = 400 then 0x80001619bd6caebb494e99188701c39962d else 0)) else (if j < 403 then (if j = 401 then 0x803f5276c38a9df73ac8a0fff7c8bb7a8e7 else 0) else (if j < 407 then (if j = 403 then 0x803ff59fd59bde40d23ec5d5c569b0b49b0 else 0) else (if j = 407 then 0x800018de9aa458eacc5d81e3a9619590991 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 343 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 343 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 343 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 343 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 343 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 343 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 343 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 343 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 343 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 343 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 343 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 343 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 343 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 343 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 343 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 343 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 343 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 343 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 343 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 343 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 343 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 343 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 343 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 343 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 343 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 343 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 343. -/
theorem checked : Rows 343 344 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row343

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
