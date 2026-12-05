import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row267
private def orth (j : Nat) : Nat := (if j < 348 then (if j < 344 then (if j = 290 then 0x5082535dcb4270155bff87d7d4033636356 else 0) else (if j = 344 then 0x5d83b1fdb04e339587ff755494878f2fb74 else 0)) else (if j < 384 then (if j = 348 then 0x4134ef61494cb055d931ba54c56bff43565 else 0) else (if j = 384 then 0x7bffff00defe8f443967fe51ceb92653cc9 else 0)))
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 267 orth unbiased (267 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 267 orth unbiased (267 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 267 orth unbiased (267 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 267 orth unbiased (267 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 267 orth unbiased (267 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 267 orth unbiased (267 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 267 orth unbiased (267 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 267 orth unbiased (267 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 13 (fun d => checkPair 267 orth unbiased (267 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 267 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 267 268 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
end Row267

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
