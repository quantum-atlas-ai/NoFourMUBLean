import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row342

private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 326 then (if j < 255 then (if j < 199 then (if j < 76 then (if j = 26 then 0x80001b724172945642447ba59c1e234e156 else 0) else (if j = 76 then 0x800015125ce8e7f5d4c94f263f969255494 else 0)) else (if j < 228 then (if j = 199 then 0x803ffdb1f2746ed2e52baf1a48fb973d4d7 else 0) else (if j = 228 then 0x800013f5938969eb69d4461f9cbe927bd3e else 0))) else (if j < 295 then (if j < 260 then (if j = 255 then 0x800017a6848eaf647945a1297a9287354e5 else 0) else (if j = 260 then 0x800015dd6e67e3fb56684f1ddc1a767ad80 else 0)) else (if j < 306 then (if j = 295 then 0x800015ce77f3e675887d52a6af8a7a56c94 else 0) else (if j = 306 then 0x800012f18b997749718433da3b737584d2c else 0)))) else (if j < 377 then (if j < 355 then (if j < 340 then (if j = 326 then 0x803ff94f9f1fc42c4a3b10332b2a6ccd822 else 0) else (if j = 340 then 0x803ffcf04408755a6e70bc648ba39612401 else 0)) else (if j < 370 then (if j = 355 then 0x80001955da551eaa02138c9ba8fa60711b2 else 0) else (if j = 370 then 0x803ffd84ef3e3537c972c9de88635d2bccd else 0))) else (if j < 398 then (if j < 378 then (if j = 377 then 0x800016b640961b37ea0e80e3ca4a4a5bd75 else 0) else (if j = 378 then 0x80001755f87d22985a0055dc5bfa0f73e07 else 0)) else (if j < 401 then (if j = 398 then 0x80001a26c3a4e3d71c1e93256a4edc408ed else 0) else (if j < 403 then (if j = 401 then 0x803ef4312bffd06bc9d26bdd0f7a814211b else 0) else (if j = 403 then 0x803ffb6bc62de53299b03db79d4da24dd65 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 342 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 342 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 342 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 342 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 342 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 342 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 342 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 342 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 342 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 342 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 342 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 342 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 342 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 342 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 342 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 342 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 342 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 342 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 342 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 342 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 342 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 342 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 342 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 342 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 342 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 342 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 342. -/
theorem checked : Rows 342 343 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row342

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
