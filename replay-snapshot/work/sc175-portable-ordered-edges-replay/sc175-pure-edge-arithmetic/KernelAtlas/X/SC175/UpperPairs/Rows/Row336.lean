import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row336
private def orth (j : Nat) : Nat := (if j < 374 then (if j < 364 then (if j = 359 then 0x53c4be1d7e670a5f14f5ffd2643d4ce10fd else 0) else (if j = 364 then 0x7fc0944bff44fae534e27db9f30b9321d8f else 0)) else (if j < 381 then (if j = 374 then 0x62453d050657fe448955ffd584971b51d22 else 0) else (if j < 395 then (if j = 381 then 0x12b7bf1d0df309552d80ffcd3e995f540da else 0) else (if j = 395 then 0x69001e648c61bea43d5df759f2eba749cfc else 0))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 381 then (if j = 373 then 0x8000188abc791579d1728866b77dac96190 else 0) else (if j = 381 then 0x800017ca806fe0b7b9d6686854b22c97625 else 0)) else (if j < 396 then (if j = 386 then 0x803ff3419bb76de84dc7a6dfe1fdfac0deb else 0) else (if j < 397 then (if j = 396 then 0x803ff8558bb21b4829db8b5feac5c0701a4 else 0) else (if j = 397 then 0x803ff85263b3d09b64d77c19f4eaba682de else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 336 orth unbiased (336 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 336 orth unbiased (336 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 336 orth unbiased (336 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 336 orth unbiased (336 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 8 (fun d => checkPair 336 orth unbiased (336 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 336 pass both released edge tests. -/
theorem checked : Rows 336 337 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row336

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
