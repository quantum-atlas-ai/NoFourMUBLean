import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row264
private def orth (j : Nat) : Nat := (if j < 347 then (if j < 334 then (if j = 317 then 0xfa2e73bd0cf70d7ffd544fd01f892afacc9 else 0) else (if j = 334 then 0x1c7243b7328a5a02b76a40fff4257a50f39 else 0)) else (if j < 363 then (if j = 347 then 0x1db2a4f34d78186117cb2e7ff4b14551b91 else 0) else (if j < 398 then (if j = 363 then 0x5a0704f6d45c938fdd4d51fff45d65b7d5f else 0) else (if j = 398 then 0x8fc0ef58f24d18cffc78e68f851cd3fe55b else 0))))
private def unbiased (j : Nat) : Nat := (if j < 372 then (if j < 365 then (if j = 363 then 0x800016be598ce603da6f914cb94a1598a27 else 0) else (if j = 365 then 0x803ff36dfd2bea586bba49d73b6453d72df else 0)) else (if j < 401 then (if j = 372 then 0x8000194152292f06832b8e10c751e38a2dd else 0) else (if j < 402 then (if j = 401 then 0x803ff6654f9c23b3af8267151b51c5bed7e else 0) else (if j = 402 then 0x800012e35092478dbdc96e9ed8f6408fd9d else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 264 orth unbiased (264 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 264 orth unbiased (264 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 264 orth unbiased (264 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 264 orth unbiased (264 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 264 orth unbiased (264 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 264 orth unbiased (264 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 264 orth unbiased (264 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 264 orth unbiased (264 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 264 orth unbiased (264 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 264 pass both released edge tests. -/
theorem checked : Rows 264 265 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16)] (by decide +kernel)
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
end Row264

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
