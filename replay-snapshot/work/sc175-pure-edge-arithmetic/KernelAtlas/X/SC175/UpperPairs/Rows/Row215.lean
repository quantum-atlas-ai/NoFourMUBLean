import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row215
private def orth (j : Nat) : Nat := (if j < 320 then (if j < 255 then (if j < 246 then (if j < 241 then (if j = 219 then 0x897ff65949453bb4174c3ada35bb6144f90 else 0) else (if j = 241 then 0x83bff499704c3bd477603956288b5b48b1a else 0)) else (if j < 249 then (if j = 246 then 0x7ffff52935303f953f7843975563a92e3c4 else 0) else (if j = 249 then 0x9cc013fa10dc559e04a75d96af24f8f8c7c else 0))) else (if j < 300 then (if j < 285 then (if j = 255 then 0x79fff4d93930bce5939d4c516693de32f6c else 0) else (if j = 285 then 0x793ff2bb37391779c3515a36c2656e4c3f5 else 0)) else (if j < 319 then (if j = 300 then 0x7abff38bb43955d6ab7e4fb5a6c58421fac else 0) else (if j = 319 then 0x65fbbfffa40158690c8fe2b8d548e43b5c5 else 0)))) else (if j < 347 then (if j < 343 then (if j < 334 then (if j = 320 then 0x79bb2433393198f9331a4ff302e99151bff else 0) else (if j = 334 then 0x337a1cd7bfecdf5b3cd64c97ffd4d307c8 else 0)) else (if j < 346 then (if j = 343 then 0x106ceffd2fdd1175fcc7e60efe60eb49dcf else 0) else (if j = 346 then 0x176ddfc51ddb99457891e7ce1ffd134ed34 else 0))) else (if j < 378 then (if j < 360 then (if j = 347 then 0x15b6730958fc10d59b83520c9dc57642bff else 0) else (if j = 360 then 0x26f953f8fdf95345379f4ad57e20f440bff else 0)) else (if j < 399 then (if j = 378 then 0x1c7d045508ffd2b437ad3a4c3fbd3458bcf else 0) else (if j = 399 then 0x83bff46bae209607737a3d79548d4d44bf4 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 398 then (if j < 378 then (if j = 376 then 0x800018ed799b277a20e29ad928c2418597b else 0) else (if j < 391 then (if j = 378 then 0x80001b32726a6216296faa640686366b593 else 0) else (if j = 391 then 0x8000174dd049b1f706577018a86e728ae00 else 0))) else (if j < 402 then (if j < 399 then (if j = 398 then 0x8000199e02815d9b1cf39e22b67db38ade0 else 0) else (if j = 399 then 0x800019f1e47ae35651eca41a58ce4578572 else 0)) else (if j < 406 then (if j = 402 then 0x8002851ae2a90019e2bb96a5993d705ae23 else 0) else (if j = 406 then 0x803f4ffdba8244e9e178f69ed42e133d227 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 215 orth unbiased (215 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 215 orth unbiased (215 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 215 orth unbiased (215 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 215 orth unbiased (215 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 215 orth unbiased (215 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 215 orth unbiased (215 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 215 orth unbiased (215 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 215 orth unbiased (215 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 215 orth unbiased (215 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 215 orth unbiased (215 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 215 orth unbiased (215 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 215 orth unbiased (215 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 1 (fun d => checkPair 215 orth unbiased (215 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 215 pass both released edge tests. -/
theorem checked : Rows 215 216 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
  · exact window160
  · exact window176
  · exact window192
end Row215

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
