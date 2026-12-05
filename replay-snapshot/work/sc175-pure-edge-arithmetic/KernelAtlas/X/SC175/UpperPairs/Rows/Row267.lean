import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row267
private def orth (j : Nat) : Nat := (if j < 348 then (if j < 344 then (if j = 290 then 0x5082535dcb4270155bff87d7d4033636356 else 0) else (if j = 344 then 0x5d83b1fdb04e339587ff755494878f2fb74 else 0)) else (if j < 384 then (if j = 348 then 0x4134ef61494cb055d931ba54c56bff43565 else 0) else (if j = 384 then 0x7bffff00defe8f443967fe51ceb92653cc9 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 366 then (if j < 344 then (if j = 327 then 0x803ffdf1d0b6dde448e98351560e4c85af9 else 0) else (if j < 365 then (if j = 344 then 0x800016f64073dd4a21d98c5f19a544905f0 else 0) else (if j = 365 then 0x803ff92dbe45aaf5feb38e8fc759c783720 else 0))) else (if j < 390 then (if j < 379 then (if j = 366 then 0x8000180e674edc277aba835c57fd42872d2 else 0) else (if j = 379 then 0x8035481e5d00734b9d8058d3f95b014c2d7 else 0)) else (if j < 407 then (if j = 390 then 0x8000199e2eb917b8c0dc8f1f0a11348fddd else 0) else (if j = 407 then 0x803bb64a7188d85ffc555798b54df0ee61b else 0))))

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

/-- The ascending pairs beginning at label 267 pass both released edge tests. -/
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

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
