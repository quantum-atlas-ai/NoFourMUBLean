import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row292
private def orth (j : Nat) : Nat := (if j < 366 then (if j < 337 then (if j = 302 then 0x14f4357ca1ffd07e6d5f45d56f70b8f951a else 0) else (if j < 358 then (if j = 337 then 0xa0c117e3a7573821dd0d613a53afff2d937 else 0) else (if j = 358 then 0xacc03927b52133e48120383ff61f5a2919c else 0))) else (if j < 384 then (if j = 366 then 0xd575151f8a35546453ff30f623416d8837e else 0) else (if j < 388 then (if j = 384 then 0xbef89543461a18e5dbff3e6f72998aaff20 else 0) else (if j = 388 then 0x920016239c32d7af10d3303fe540ecd99a1 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 398 then (if j < 348 then (if j = 339 then 0x800019927f6fdb75265e7222e7b60263e8c else 0) else (if j = 348 then 0x800015ea415deb46da645f24e8ae3461651 else 0)) else (if j < 404 then (if j = 398 then 0x803ffd34f174241cf8734c67d69f1b61e09 else 0) else (if j = 404 then 0x803d375950f5870a12103564fffdd03de15 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 292 orth unbiased (292 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 292 orth unbiased (292 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 292 orth unbiased (292 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 292 orth unbiased (292 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 292 orth unbiased (292 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 292 orth unbiased (292 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 292 orth unbiased (292 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 4 (fun d => checkPair 292 orth unbiased (292 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 292 pass both released edge tests. -/
theorem checked : Rows 292 293 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
end Row292

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
