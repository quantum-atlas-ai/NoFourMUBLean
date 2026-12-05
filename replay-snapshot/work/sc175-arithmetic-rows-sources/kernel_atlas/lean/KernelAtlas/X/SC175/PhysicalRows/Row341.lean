import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row341

private def orth (j : Nat) : Nat := (if j < 153 then (if j < 39 then (if j < 20 then (if j < 10 then (if j = 8 then 0x74fff40d07e10ebebdd865144e3d36f4491 else 0) else (if j < 15 then (if j = 10 then 0xc5b5b4572e5c0fafd95c513ff40d7cce106 else 0) else (if j = 15 then 0xa001a5475f54bff161a6437ee1fbb06ad2b else 0))) else (if j < 34 then (if j = 20 then 0x79bffeb4f64ed13fa526fb5b53a902e24e9 else 0) else (if j < 37 then (if j = 34 then 0xd676a4fb5a43d1bffd3e467e44e10fdad51 else 0) else (if j = 37 then 0xd476e4e767578e0ffd2347ff73cd4bdd936 else 0)))) else (if j < 106 then (if j < 87 then (if j = 39 then 0x7bbfffd0db4c0fbf4d33f35a44a0dafa4a4 else 0) else (if j < 89 then (if j = 87 then 0x93401593814e3c01b1b849bc1323b776cbe else 0) else (if j = 89 then 0x7cbff45ccdd08fff2e1047cebf8548e9928 else 0))) else (if j < 121 then (if j = 106 then 0x7d7ff42ca9e44eef1e0751506f3922fd0d1 else 0) else (if j < 138 then (if j = 121 then 0xd5fad437ba5b0aeffd1f47bd03e968fb8c3 else 0) else (if j = 138 then 0x85c106ab4f527af161b752fff2dba25cceb else 0))))) else (if j < 334 then (if j < 285 then (if j < 198 then (if j = 153 then 0x7a3ff4bd43d88c1f89895399edd98ae687a else 0) else (if j < 242 then (if j = 198 then 0x84fff4e8f9d852df616643992f0532dd4f8 else 0) else (if j = 242 then 0x863fff910e42166f20d8e7d845b09bf64fc else 0))) else (if j < 300 then (if j = 285 then 0xc63b138b7a56ce7ffd6359be83994de88de else 0) else (if j < 320 then (if j = 300 then 0xd839940fb1478f8ffd3644bcb52530fd4b5 else 0) else (if j = 320 then 0xbcfb53c747608e2ffd65597d23f5a9db4b7 else 0)))) else (if j < 362 then (if j < 343 then (if j = 334 then 0x7afff48ccdd0cf4e4e455b8b7e6944fe504 else 0) else (if j < 347 then (if j = 343 then 0xa881b613573fbee249a7373ff2db7969d4e else 0) else (if j = 347 then 0x76fff4ad1dc68cde8e2f5d0f3dd581ee8ea else 0))) else (if j < 376 then (if j = 362 then 0x7d0136bf8a52bcf0bd7e52fd42cfff558d8 else 0) else (if j < 399 then (if j = 376 then 0xdb3a33ebe94f4ebfdcfe473de400f6ffd11 else 0) else (if j = 399 then 0xcbf6e4c33455cfdffd49477eb4d16fd210d else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 334 then (if j < 198 then (if j < 87 then (if j < 15 then (if j = 8 then 0x8000178a51696537161092dec6528089590 else 0) else (if j = 15 then 0x800017e1e9935b4921d59b56e86a199fd72 else 0)) else (if j < 89 then (if j = 87 then 0x8000189db0895ae852439a5718520e9e58b else 0) else (if j = 89 then 0x8000193a568f1ee6b58498a1d6129987547 else 0))) else (if j < 242 then (if j < 227 then (if j = 198 then 0x80001a31d580a7f561c6a29d459aa08cd6a else 0) else (if j = 227 then 0x80001615f793e55602607919a85eb78d181 else 0)) else (if j < 333 then (if j = 242 then 0x8000165e656c25a7ea00825c6776ca88d67 else 0) else (if j = 333 then 0x803ffce91f84d4aad19758aba74afb8d4e3 else 0)))) else (if j < 365 then (if j < 347 then (if j < 346 then (if j = 334 then 0x800017b2c0859ed839438fa3c6a28e8493e else 0) else (if j = 346 then 0x80001a619da1d2b7f61ca4974879ef8e9b3 else 0)) else (if j < 348 then (if j = 347 then 0x800018ba8a6be1467de69462363a898296b else 0) else (if j = 348 then 0x803ff63a6c53b5f44647b4d9b63d6dc5d7f else 0))) else (if j < 389 then (if j < 378 then (if j = 365 then 0x8000180d7e55683a760b9dd6473668a914c else 0) else (if j = 378 then 0x800019fe5f7664153db9986315fa72751a9 else 0)) else (if j < 390 then (if j = 389 then 0x803f2828d152dc4f723a5c116a3d1cffdd0 else 0) else (if j < 400 then (if j = 390 then 0x803ff71dafe058aa28f574643461fc91693 else 0) else (if j = 400 then 0x8000162e566e1e6b999b92645665f17e9ee else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 341 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 341 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 341 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 341 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 341 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 341 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 341 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 341 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 341 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 341 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 341 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 341 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 341 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 341 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 341 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 341 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 341 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 341 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 341 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 341 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 341 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 341 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 341 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 341 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 341 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 341 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 341. -/
theorem checked : Rows 341 342 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row341

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
