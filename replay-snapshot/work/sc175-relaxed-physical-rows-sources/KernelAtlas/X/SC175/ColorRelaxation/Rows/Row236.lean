import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row236
private def orth (j : Nat) : Nat := (if j < 290 then (if j < 250 then (if j < 247 then (if j = 237 then 0x162b938bff4377a5613f69f6d337f42d975 else 0) else (if j = 247 then 0x1c765e590845fff3896af852726bbd5a936 else 0)) else (if j < 258 then (if j = 250 then 0x1b34e427ff31b885fd2b5fb8840bd926187 else 0) else (if j < 266 then (if j = 258 then 0x1aef8c9ce163bef42571ffd8d3ab0e5f4ff else 0) else (if j = 266 then 0xbe9f317ff4eb934495d797b22eba739125 else 0)))) else (if j < 366 then (if j < 344 then (if j = 290 then 0x758014d9155f37f53b6d6a98d357404af89 else 0) else (if j < 348 then (if j = 344 then 0x814012f10967fa7583965a14f43399367cc else 0) else (if j = 348 then 0x1fb47f6cea477ad48d4ee355340bff3c12f else 0))) else (if j < 384 then (if j = 366 then 0x6e7ffe30dadc8b65960dfbd38d5d395fcca else 0) else (if j < 388 then (if j = 384 then 0x757d9d60f5cc48a5e67fffd4fd8c8f5915b else 0) else (if j = 388 then 0xeeb4247ff4db9258d4455bc42cffa45525 else 0)))))
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 236 orth unbiased (236 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 236 orth unbiased (236 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 236 orth unbiased (236 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 236 orth unbiased (236 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 236 orth unbiased (236 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 236 orth unbiased (236 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 236 orth unbiased (236 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 236 orth unbiased (236 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 236 orth unbiased (236 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 236 orth unbiased (236 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 12 (fun d => checkPair 236 orth unbiased (236 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 236 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 236 237 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row236

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
