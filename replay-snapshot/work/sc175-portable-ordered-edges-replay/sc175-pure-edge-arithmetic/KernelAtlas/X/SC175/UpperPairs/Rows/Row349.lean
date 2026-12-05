import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row349
private def orth (j : Nat) : Nat := (if j < 376 then (if j < 362 then (if j = 356 then 0xd8f6d2d7a1759723bb75503ff395364c376 else 0) else (if j = 362 then 0x7341765fca4db7c3391f4d7823efff4f512 else 0)) else (if j < 399 then (if j = 376 then 0xd7b3d44bfb4a562d5d125474e4fce7ffd3c else 0) else (if j = 399 then 0xe739b39bf63dd30fbd0d3dfff4d506f60f8 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 368 then (if j < 360 then (if j = 356 then 0x8000179204799f1ad18c94de57c1d987de1 else 0) else (if j = 360 then 0x800018bdbb59a876728d91e12615ff6c273 else 0)) else (if j < 378 then (if j = 368 then 0x803ffa63581d9548563032779a750d42f08 else 0) else (if j = 378 then 0x800019fe7f7022453dcf9627d5a2325ce1f else 0))) else (if j < 393 then (if j < 391 then (if j = 385 then 0x803ff87fb658094786552ff519b9715e699 else 0) else (if j = 391 then 0x800018d29a2ddfba11fb98a6d551638a651 else 0)) else (if j < 398 then (if j = 393 then 0x803ffb0d1ba4eab6ed2a73abb6491d752f4 else 0) else (if j < 400 then (if j = 398 then 0x803ffa954890ef3abc2fa02ad3a2488917f else 0) else (if j = 400 then 0x8000161676609e3bd5ac91a80599a17da3d else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 349 orth unbiased (349 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 349 orth unbiased (349 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 349 orth unbiased (349 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 11 (fun d => checkPair 349 orth unbiased (349 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 349 pass both released edge tests. -/
theorem checked : Rows 349 350 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row349

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
