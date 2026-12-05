import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row308
private def orth (j : Nat) : Nat := (if j < 356 then (if j < 346 then (if j = 343 then 0x78c01ec50a4614bf8501f3963488e4f58f3 else 0) else (if j = 346 then 0x79401e4d1a4ecf4f9141f39c83cd00e08f5 else 0)) else (if j < 404 then (if j = 356 then 0x1e722458f5de4faeb9d45811ce5920ffcd0 else 0) else (if j = 404 then 0x6822a6d9d069801f82f47f5389fdddb918b else 0)))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 362 then (if j < 333 then (if j = 317 then 0x8000185db990a09a794796d338e229ad95b else 0) else (if j = 333 then 0x803ff9f29e71a364d5b5a8d6e6198ecc1aa else 0)) else (if j < 366 then (if j = 362 then 0x8000154dfb7f2ca626627459887ac6839a4 else 0) else (if j < 372 then (if j = 366 then 0x803ff81976989c489a397b5f4635b79ce67 else 0) else (if j = 372 then 0x800018894950e8aab61ba313d76a67b4d23 else 0)))) else (if j < 390 then (if j < 385 then (if j = 379 then 0x80001702c453a14b354d64a278ca418e19b else 0) else (if j = 385 then 0x803ff3e9c77142efb75fbad04686a3df450 else 0)) else (if j < 394 then (if j = 390 then 0x803ff7eeeaac9374960c7d51db41efce0f8 else 0) else (if j < 405 then (if j = 394 then 0x803ffae20e7c174805d5669ef797099d514 else 0) else (if j = 405 then 0x80001741b09ad2264f60b1a3085db97d944 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 308 orth unbiased (308 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 308 orth unbiased (308 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 308 orth unbiased (308 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 308 orth unbiased (308 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 308 orth unbiased (308 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 308 orth unbiased (308 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 4 (fun d => checkPair 308 orth unbiased (308 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 308 pass both released edge tests. -/
theorem checked : Rows 308 309 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 4)] (by decide +kernel)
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
end Row308

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
