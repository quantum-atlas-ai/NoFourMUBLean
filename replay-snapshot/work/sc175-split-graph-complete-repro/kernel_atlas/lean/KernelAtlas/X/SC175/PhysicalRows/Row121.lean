import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row121

private def orth (j : Nat) : Nat := (if j < 215 then (if j < 125 then (if j < 85 then (if j < 30 then (if j < 23 then (if j = 11 then 0x767ff35b656359f427915478d3895f67f43 else 0) else (if j = 23 then 0x11f92f58d83dda2f08f8ffd26558d4efcf2 else 0)) else (if j < 60 then (if j = 30 then 0x82001488aff254de618252137f38baf791b else 0) else (if j = 60 then 0x6ec014d53cea4f1eb149521d4e4941d24c9 else 0))) else (if j < 96 then (if j < 86 then (if j = 85 then 0x7abff4df604f9c53df6f50f514d9017675c else 0) else (if j = 86 then 0xf762ffd053797ef9cb9f29a55d446f1510 else 0)) else (if j < 103 then (if j = 96 then 0x5480e43503ffd09ed5335eddae10cef348c else 0) else (if j < 120 then (if j = 103 then 0x3135c4c7184d956fc53b527ff52d27bd151 else 0) else (if j = 120 then 0xbb0efd4a33bd98f111dffd54548cef18c8 else 0))))) else (if j < 152 then (if j < 130 then (if j < 126 then (if j = 125 then 0x574024952cffd2cebcd556e40eb0dfcec9e else 0) else (if j = 126 then 0x7bfff6b75c47f9d31577437eb3ef4e4919b else 0)) else (if j < 135 then (if j = 130 then 0x74bff5a7934cba52bd7e42b874039d6a528 else 0) else (if j = 135 then 0x7abff2ff906a55633be3463cf2b17a60f70 else 0))) else (if j < 181 then (if j < 174 then (if j = 152 then 0x27b5247fb24f138ec10b5236658907ffcea else 0) else (if j = 174 then 0x1c71df00de49daee090addd4e630c1ffcef else 0)) else (if j < 183 then (if j = 181 then 0x1676137ba04f10bffd3c567db49128ef4c3 else 0) else (if j < 194 then (if j = 183 then 0x6f7ff6778853ba41918456ffc39fa73d127 else 0) else (if j = 194 then 0x2cf9a4c37334993ffcf83d7dc6b0e5e4d0a else 0)))))) else (if j < 307 then (if j < 248 then (if j < 221 then (if j < 217 then (if j = 215 then 0x7bbff4b3653a5bc39fe33d3883655488337 else 0) else (if j = 217 then 0x843ff78f8037b793916244f9e51b8d49957 else 0)) else (if j < 240 then (if j = 221 then 0x2db8d4a36c43d59ffd0450ffe4f0bcd8566 else 0) else (if j = 240 then 0x7a3ff4ff614aba741d8934b7941f327c18c else 0))) else (if j < 256 then (if j < 254 then (if j = 248 then 0x80bff3d38572d6423bca403f9471393fbb5 else 0) else (if j = 254 then 0x7f00146d05e18f4e05e55f113e4116f5cf3 else 0)) else (if j < 278 then (if j = 256 then 0x22b44403775191ffe92a57fff42504da52c else 0) else (if j < 284 then (if j = 278 then 0x7c3ff45f83671a428786483bf554e4517a4 else 0) else (if j = 284 then 0x5f3af54944f951f692effd763b501f20d5 else 0))))) else (if j < 349 then (if j < 313 then (if j < 311 then (if j = 307 then 0x827ff41faa565811e3fe3a7c53bd17687ab else 0) else (if j = 311 then 0x16f4ff50b93d5f9ee0cefa0e1558e3ffcfd else 0)) else (if j < 341 then (if j = 313 then 0x85bff737752f78d431662fbb553b2c5b9a5 else 0) else (if j = 341 then 0x2a7ad47bd03e968fb8c3437ba5b0aeffd1f else 0))) else (if j < 361 then (if j < 352 then (if j = 349 then 0x27f6c4e37b49129fe90641bff53937dbd06 else 0) else (if j = 352 then 0x86c0154ce2e5951e7d454259aef0f6de134 else 0)) else (if j < 380 then (if j = 361 then 0x5940141935f34c9ea98664db0db92ce9c7c else 0) else (if j < 386 then (if j = 380 then 0x253a6ed908449deea4aae3904638b5ffd2d else 0) else (if j = 386 then 0x18b9538fe04d129f71045dfc13bcdaffd01 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 385 then (if j = 352 then 0x80001a921983e2962d80941ff712087261c else 0) else (if j = 385 then 0x803cc006769553af16345dd19b14cceda29 else 0)) else (if j < 404 then (if j = 391 then 0x80001732b02f72d91d5461e3895a37849a2 else 0) else (if j = 404 then 0x8000177192854f0c3a7f8e96b9019a9921d else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 121 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 121 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 121 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 121 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 121 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 121 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 121 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 121 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 121 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 121 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 121 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 121 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 121 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 121 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 121 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 121 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 121 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 121 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 121 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 121 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 121 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 121 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 121 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 121 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 121 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 121 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 121. -/
theorem checked : Rows 121 122 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row121

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
