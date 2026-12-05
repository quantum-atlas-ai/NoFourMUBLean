import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row304
private def orth (j : Nat) : Nat := (if j < 358 then (if j < 337 then (if j = 325 then 0x833c6427ff517583f55e87f633177a3057e else 0) else (if j = 337 then 0xd9344eccbe6136f4c969ced9228fff4f156 else 0)) else (if j < 371 then (if j = 358 then 0xd87c6eacf648ff348129ffd2f4e79d35927 else 0) else (if j = 371 then 0x87bff327f459f803c969773b42df894591b else 0)))
private def unbiased (j : Nat) : Nat := (if j < 390 then (if j < 379 then (if j = 339 then 0x800019e6937d91f7d1eb9a67e6f9849cd64 else 0) else (if j < 385 then (if j = 379 then 0x803a2ef9fb0059c92a60d026e4fd43b88ee else 0) else (if j = 385 then 0x8000168ec895d7d62e368166490e3d5e99c else 0))) else (if j < 392 then (if j = 390 then 0x8000173e1995e6486d416468b56e63955d2 else 0) else (if j < 397 then (if j = 392 then 0x803ff7f5a58a506607ae952ed2ba49c70ad else 0) else (if j = 397 then 0x803cb537ff63142b8106837ac73d4f7e52f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 304 orth unbiased (304 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 304 orth unbiased (304 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 304 orth unbiased (304 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 304 orth unbiased (304 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 304 orth unbiased (304 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 304 orth unbiased (304 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 8 (fun d => checkPair 304 orth unbiased (304 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 304 pass both released edge tests. -/
theorem checked : Rows 304 305 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
end Row304

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
