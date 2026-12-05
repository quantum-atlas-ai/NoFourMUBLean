import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row399

private def orth (j : Nat) : Nat := (if j < 194 then (if j < 130 then (if j < 103 then (if j < 85 then (if j = 11 then 0x78bff2cf986cd3d473a85c7a728d6a56782 else 0) else (if j < 86 then (if j = 85 then 0x7c3ff3e3a55b95e4438658f713e11962393 else 0) else (if j = 86 then 0x18b52ffcc25dd87e00c0e5d9c550abf2d03 else 0))) else (if j < 120 then (if j = 103 then 0x263903d39252d3bf51204b3ff3dd3ad5150 else 0) else (if j < 126 then (if j = 120 then 0x1070bffc5e5dd9cdf113f69574a102f5cce else 0) else (if j = 126 then 0x847ff54f804c7d643119367c43737b5ada2 else 0)))) else (if j < 174 then (if j < 135 then (if j = 130 then 0x7d3ff447b24e3c8471203736c367bf77144 else 0) else (if j < 152 then (if j = 135 then 0x7c3ff2b7a3745043bfec4e3e01a98a54fa1 else 0) else (if j = 152 then 0x2f737443e458d4ccad325730f4c93fffd25 else 0))) else (if j < 181 then (if j = 174 then 0x20f18f549c6a5aecd503d515c594faffcf2 else 0) else (if j < 183 then (if j = 181 then 0x1935e317ff58114e0d4557b8c38952fa8f9 else 0) else (if j = 183 then 0x79bff5239e56bc33392e487cd337b850d4a else 0))))) else (if j < 278 then (if j < 221 then (if j < 215 then (if j = 194 then 0x23fbc39bff3f174efceb39fba580f4fd517 else 0) else (if j < 217 then (if j = 215 then 0x7cbff3d79548d4d44bf446bae209607737a else 0) else (if j = 217 then 0x8b3ff633aa40fa5475053ab7948bbc5815e else 0))) else (if j < 248 then (if j = 221 then 0x233c43b3ff4513ef44f2493f4384dbf5158 else 0) else (if j < 256 then (if j = 248 then 0x80bff3778e7f91b2c7cc493f738d6136fc6 else 0) else (if j = 256 then 0x1637732ffa5150af491a50bff29116f7129 else 0)))) else (if j < 311 then (if j < 284 then (if j = 278 then 0x7d7ff3c79e7654f2fb8b4f7c749d0d42fbd else 0) else (if j < 307 then (if j = 284 then 0x474bffc3169169e911ffc9762ad2cfecc6 else 0) else (if j = 307 then 0x83bff397ba649272c3f841bd62dd355c3c9 else 0))) else (if j < 341 then (if j = 311 then 0x1bb49f586c5ea03d98dbf18fa48123ffcfd else 0) else (if j < 349 then (if j = 341 then 0x3476e477eb4d16fd210d4c33455cfdffd49 else 0) else (if j = 349 then 0x1939b3dfff4d506f60f839bf63dd30fbd0d else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 278 then (if j < 174 then (if j < 120 then (if j < 103 then (if j = 11 then 0x800018b98197e38949689ddc778e2672dee else 0) else (if j = 103 then 0x800018bdf9852324fe52a0db67021263e65 else 0)) else (if j < 126 then (if j = 120 then 0x8000179222809f572a3a8163a6de3259273 else 0) else (if j < 130 then (if j = 126 then 0x800017f1f890199995cea91d96d9d16de46 else 0) else (if j = 130 then 0x8000194daf9b9c95f24baba0d6e1b25a672 else 0)))) else (if j < 194 then (if j < 183 then (if j = 174 then 0x800015be9570df48563083e5f6aa3d4ba7d else 0) else (if j = 183 then 0x8000160df9856079361b9b1ee725cc6ea58 else 0)) else (if j < 215 then (if j = 194 then 0x80001a31a46422a7224fa99ef6022f56264 else 0) else (if j < 217 then (if j = 215 then 0x80001a41a58ce45785729f1e47ae35651ec else 0) else (if j = 217 then 0x800018b9bb7bdd18e61ea75e96d1b96ce5b else 0))))) else (if j < 353 then (if j < 311 then (if j < 284 then (if j = 278 then 0x8000178dcb5ae509ea1ea41c662631809ed else 0) else (if j = 284 then 0x800017722b991b766a447de3f7661557281 else 0)) else (if j < 348 then (if j = 311 then 0x800017d2bb775b384daf816766e20152284 else 0) else (if j < 352 then (if j = 348 then 0x803f35bd6a47e5c6b7ff86d446512f7e3e6 else 0) else (if j = 352 then 0x800019c6527ae19635ac9d65f5265357633 else 0)))) else (if j < 380 then (if j < 361 then (if j = 353 then 0x803ffb619c8458f9d57762ee862697605ec else 0) else (if j < 374 then (if j = 361 then 0x8000183a5d48a396a6919222d5ca335be78 else 0) else (if j = 374 then 0x803ffa468d702306b545bf20c4198c86e4a else 0))) else (if j < 393 then (if j = 380 then 0x800015b6ba7ce03776067727477a274fe6b else 0) else (if j < 400 then (if j = 393 then 0x803e3ffd346d6ac4c13cf3224449aa4d220 else 0) else (if j = 400 then 0x8000131ea28be6ebf8fd566789225c82583 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 399 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 399 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 399 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 399 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 399 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 399 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 399 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 399 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 399 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 399 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 399 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 399 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 399 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 399 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 399 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 399 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 399 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 399 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 399 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 399 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 399 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 399 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 399 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 399 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 399 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 399 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 399. -/
theorem checked : Rows 399 400 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row399

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
