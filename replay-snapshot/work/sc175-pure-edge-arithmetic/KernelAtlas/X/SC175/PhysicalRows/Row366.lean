import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row366

private def orth (j : Nat) : Nat := (if j < 178 then (if j < 62 then (if j < 46 then (if j < 22 then (if j = 7 then 0x92ffffbd2ae91a556c42ff0d5ee1063bd81 else 0) else (if j = 22 then 0x5d80152d4a49b9c383c93553767f7846bc3 else 0)) else (if j < 57 then (if j = 46 then 0x7efd5f40f5d7dec5b483e2cf7ffccb52d6a else 0) else (if j = 57 then 0x2c77b3bd15dc54b507ff59524ff0e645b7f else 0))) else (if j < 71 then (if j < 70 then (if j = 62 then 0x293ac28532f392a4dbff52cd5f710f3dbff else 0) else (if j = 70 then 0x16b4a29bbd3894665fdd4b7b45b51f253ff else 0)) else (if j < 122 then (if j = 71 then 0x2abb82877d3b94280fae517ad3216438fff else 0) else (if j < 172 then (if j = 122 then 0x828015594133b91507c94ecfb547ed3aba2 else 0) else (if j = 172 then 0x15739473911a16d70fbc3ffe63a0dc567ff else 0))))) else (if j < 291 then (if j < 236 then (if j < 193 then (if j = 178 then 0x873ffe7d05db9bd5d8bce7115e70f64ad92 else 0) else (if j = 193 then 0x1ff813ccffe8965423ff4b112facd057fa8 else 0)) else (if j < 261 then (if j = 236 then 0x91ffffbd38d5d395fccae30dadc8b65960d else 0) else (if j < 263 then (if j = 261 then 0x35fed26d33f211e537ff5f0e7f211e337e9 else 0) else (if j = 263 then 0x30f573c538d61594f3e959cf3ffd0952b54 else 0)))) else (if j < 312 then (if j < 292 then (if j = 291 then 0x2637a3ed07f2138527b44a53cdd51943bff else 0) else (if j = 292 then 0x2af5130f623416d8837e51f8a35546453ff else 0)) else (if j < 322 then (if j = 312 then 0x3e3d42395de511c597ff628a9f595b3cfa9 else 0) else (if j < 379 then (if j = 322 then 0x20f9920f7435162783f3553ca40cd6427ff else 0) else (if j = 379 then 0x55a6f7bee200565da2603f33e3919e9b2d8 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 316 then (if j < 172 then (if j < 71 then (if j < 45 then (if j = 22 then 0x800019ba0d8e15d889ceae6356618b74a1d else 0) else (if j = 45 then 0x80001a058f83a7d84d53a25af6b2157d213 else 0)) else (if j < 158 then (if j = 71 then 0x80001865c4a2a0c7c19da3db37ddf574a00 else 0) else (if j = 158 then 0x800019aa5b6f19d9558eace485c18875637 else 0))) else (if j < 267 then (if j < 178 then (if j = 172 then 0x8000185a3299a3d515d0a75be7e20467e0b else 0) else (if j = 178 then 0x800016a60660a15916747ee4c501fa79a99 else 0)) else (if j < 308 then (if j = 267 then 0x80001835c57fd42872d280e674edc277aba else 0) else (if j = 308 then 0x803ff7b5f4635b79ce6781976989c489a39 else 0)))) else (if j < 375 then (if j < 373 then (if j < 321 then (if j = 316 then 0x800018f6a097d9d47e078ee1b6520176a3b else 0) else (if j = 321 then 0x8000172e476099b9827175e67571db8467b else 0)) else (if j < 374 then (if j = 373 then 0x803ff53bb72b6819417e7ff0d1070250a6f else 0) else (if j = 374 then 0x80001b321374d5f9e576b0a346119a7b200 else 0))) else (if j < 400 then (if j < 382 then (if j = 375 then 0x800017eda79ce0e58a7997a2d7e58568a55 else 0) else (if j = 382 then 0x8000150d7a9de5e7828e629868364790a59 else 0)) else (if j < 404 then (if j = 400 then 0x803ca4021cffdd781509ba905ea1fb3a186 else 0) else (if j = 404 then 0x803ff48aad4021eb0e50bb9fb9cd8a3ee1f else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 366 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 366 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 366 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 366 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 366 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 366 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 366 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 366 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 366 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 366 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 366 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 366 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 366 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 366 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 366 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 366 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 366 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 366 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 366 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 366 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 366 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 366 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 366 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 366 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 366 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 366 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 366. -/
theorem checked : Rows 366 367 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row366

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
