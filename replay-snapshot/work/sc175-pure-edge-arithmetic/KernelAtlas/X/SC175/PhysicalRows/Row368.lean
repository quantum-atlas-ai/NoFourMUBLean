import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row368

private def orth (j : Nat) : Nat := (if j = 397 then 0x9cc067cac0a22f361c4bcd001c8ed350993 else 0)
private def unbiased (j : Nat) : Nat := (if j < 316 then (if j < 223 then (if j < 114 then (if j < 56 then (if j = 27 then 0x803d9223569a64ab449e852bd144c7ffe18 else 0) else (if j < 107 then (if j = 56 then 0x803ff34b41805dbd28c6746e819cf4fedf1 else 0) else (if j = 107 then 0x803ffd49cb7af5b294f8d04690bb22b5e2f else 0))) else (if j < 195 then (if j < 164 then (if j = 114 then 0x803ffe2a5a8b70525854c783300761b8e6a else 0) else (if j = 164 then 0x803ff8ea49d643c2c3392483bb5610ab7a0 else 0)) else (if j < 220 then (if j = 195 then 0x803de6134855179c7d485a2b839146ffdb8 else 0) else (if j = 220 then 0x80001548b25466ff3e6d5808a4b661fea8e else 0)))) else (if j < 273 then (if j < 250 then (if j = 223 then 0x803fff91a873ec62fd20bc07801364bc240 else 0) else (if j < 251 then (if j = 250 then 0x800017261a85a37849bd66a0a659d5c05ef else 0) else (if j = 251 then 0x80001969cb79e1f7e1dd6b9867bdeba6259 else 0))) else (if j < 303 then (if j < 281 then (if j = 273 then 0x803cd4a37f789e5adcdc71e7f2f911ffded else 0) else (if j = 281 then 0x803ffe29f55ef153e8f7c44621273fb2e3a else 0)) else (if j < 310 then (if j = 303 then 0x803ff7c990dd903343342f8a8b59b29bfa3 else 0) else (if j = 310 then 0x803d140f5c6fd9ac812769ae326515ffdca else 0))))) else (if j < 388 then (if j < 349 then (if j < 329 then (if j = 316 then 0x803ff59fb85017ab355a5dabe4cd3af917b else 0) else (if j < 339 then (if j = 329 then 0x803ffd919e3f7375b95cca8a427b1ca01f8 else 0) else (if j = 339 then 0x8000193e659b5396720a831d57c97282ab2 else 0))) else (if j < 373 then (if j < 357 then (if j = 349 then 0x803ff32779a750d42f08a63581d95485630 else 0) else (if j = 357 then 0x803ff2453edf1ca7ab015ed30acd2a78f96 else 0)) else (if j < 383 then (if j = 373 then 0x800015bda78ca449f9f65bd3396a239867f else 0) else (if j = 383 then 0x803ffd9d3c2eec8789f8c70fb36f218cdbb else 0)))) else (if j < 396 then (if j < 393 then (if j = 388 then 0x800015969e8ea6c661c0521e363a21cfde7 else 0) else (if j < 394 then (if j = 393 then 0x80298b54d58ebff5a0b57315d4322db76c1 else 0) else (if j = 394 then 0x80001975824fe19a1e42a55104767c9a658 else 0))) else (if j < 406 then (if j < 403 then (if j = 396 then 0x803ff80abff280eb04a662cc6cb6d29415f else 0) else (if j = 403 then 0x802997b39a879510070a730ee4be3bb92f8 else 0)) else (if j < 407 then (if j = 406 then 0x800019be3563870aaeb29debf4e51196627 else 0) else (if j = 407 then 0x803ff69b8fd1036b547d60cbad52e48357f else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 368 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 368 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 368 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 368 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 368 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 368 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 368 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 368 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 368 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 368 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 368 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 368 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 368 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 368 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 368 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 368 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 368 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 368 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 368 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 368 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 368 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 368 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 368 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 368 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 368 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 368 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 368. -/
theorem checked : Rows 368 369 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row368

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
