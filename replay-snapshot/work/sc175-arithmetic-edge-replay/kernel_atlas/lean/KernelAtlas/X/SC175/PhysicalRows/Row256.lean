import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row256

private def orth (j : Nat) : Nat := (if j < 153 then (if j < 52 then (if j < 20 then (if j < 10 then (if j < 8 then (if j = 3 then 0xfcb29457ff2d14b44fd932f8a300fe8d7b8 else 0) else (if j = 8 then 0x81fff5a0a8fb107e057c58dafe30c4fa4b5 else 0)) else (if j < 15 then (if j = 10 then 0xdb3474e3c63651bf0d4b433ff45521e1d38 else 0) else (if j = 15 then 0x8cc01677be463b728934357f9377c253148 else 0))) else (if j < 34 then (if j < 28 then (if j = 20 then 0x793ffd18a050dd7e915cfa1414355ada507 else 0) else (if j = 28 then 0xffef44fbf23cd0836ff91e7cb3553f6f3ec else 0)) else (if j < 37 then (if j = 34 then 0xf1b46617ff1315bf1510337ed58886f099c else 0) else (if j < 39 then (if j = 37 then 0xed7445f3ff3190fedcf9377f8444d3f257e else 0) else (if j = 39 then 0x793ffe544f501bde817ff3d265093ff78ac else 0))))) else (if j < 95 then (if j < 87 then (if j < 64 then (if j = 52 then 0xf0764453f2551193c79b377a3435075bbff else 0) else (if j = 64 then 0x314829bc73fff69021ad341e9e6783508e9 else 0)) else (if j < 89 then (if j = 87 then 0x80c0165be13777136561377ba503b5624eb else 0) else (if j = 89 then 0x877ff5e46cee118e91a631976fbce5efd31 else 0))) else (if j < 106 then (if j < 101 then (if j = 95 then 0x4f09a7c401d276b426513a5e9de7016551f else 0) else (if j = 101 then 0x80bffd78fe4fdb1df537db5a3628e9dc10d else 0)) else (if j < 121 then (if j = 106 then 0x88be85a84efd102e95ac41180f0cd0ffcea else 0) else (if j < 138 then (if j = 121 then 0xddb4457fff42504da52c403775191ffe92a else 0) else (if j = 138 then 0x7241779ba83c3602fd64473ff4839d41123 else 0)))))) else (if j < 334 then (if j < 227 then (if j < 198 then (if j < 173 then (if j = 153 then 0x87bff690d5f14e2e3d5149a10d811fe7cab else 0) else (if j = 173 then 0x8dc016ebbe2eb6e4c92e293a35a38155d79 else 0)) else (if j < 207 then (if j = 198 then 0x913ff6d08bf495ce350735617eb8d7dd51b else 0) else (if j = 207 then 0xf4f20373ff440fd49ff1343cb1dd6483b7d else 0))) else (if j < 285 then (if j < 242 then (if j = 227 then 0x81bffc60e361d8fda985da5a34fd52d7506 else 0) else (if j = 242 then 0x88bffd74f247226dfcf0da527698e8ef525 else 0)) else (if j < 300 then (if j = 285 then 0xdcf89467ff34913ef5464d7d641cd6fa130 else 0) else (if j < 320 then (if j = 300 then 0xdf33952fff28951dfd433b37864cf1ffd1a else 0) else (if j = 320 then 0xd67b445bff3ccf5ec153487cf45d3cf54e8 else 0))))) else (if j < 356 then (if j < 346 then (if j < 343 then (if j = 334 then 0x86fe05dc95e7920dadcb46544e94d8ffd27 else 0) else (if j = 343 then 0x95c0e72fba2ef8c3f537253ff4c77753179 else 0)) else (if j < 347 then (if j = 346 then 0xab00151fda36fb44354117fce4778375d5b else 0) else (if j = 347 then 0x83bff630c5e08efda5d44c96de0d05f78fc else 0))) else (if j < 362 then (if j < 360 then (if j = 356 then 0xea779393e459d3e3fb953cfff349395bb94 else 0) else (if j = 360 then 0x89fff624b3ff513e5d1d51a39dc4d4e809b else 0)) else (if j < 376 then (if j = 362 then 0x670227a7cc4179f1d133527bb40fff3e900 else 0) else (if j < 399 then (if j = 376 then 0xde725543ff3d94fdccf94c760500d1ff560 else 0) else (if j = 399 then 0xea37750bff29116f712932ffa5150af491a else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 378 then (if j < 360 then (if j = 37 then 0x80001835eb9926162db865e079b244719ec else 0) else (if j = 360 then 0x80001855a156ea96b29b72a1979a226e65b else 0)) else (if j < 391 then (if j = 378 then 0x80001a62aa7221a4e9a37f27c6d2565fe00 else 0) else (if j < 393 then (if j = 391 then 0x800018f2c3106ae931c58e6486459184e4a else 0) else (if j = 393 then 0x803ffc5cdd90b2d690f9643086813a75eb8 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 256 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 256 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 256 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 256 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 256 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 256 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 256 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 256 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 256 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 256 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 256 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 256 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 256 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 256 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 256 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 256 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 256 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 256 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 256 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 256 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 256 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 256 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 256 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 256 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 256 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 256 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 256. -/
theorem checked : Rows 256 257 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row256

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
