import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row288
private def orth (j : Nat) : Nat := (if j < 339 then (if j < 337 then (if j = 302 then 0x6dd37104f88b1f95a7598b1fad41ffcbe else 0) else (if j = 337 then 0xb70396c3535e3db0c579643b9297ff42909 else 0)) else (if j < 388 then (if j = 339 then 0x83264395bf0c71ffd6450d53ed5aae387d else 0) else (if j = 388 then 0xa78665e2f152544f9525483ff4e543b7987 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 385 then (if j = 339 then 0x800019d654731d651a508cdb070a317b23e else 0) else (if j < 388 then (if j = 385 then 0x800513ef7f81c01a26f5911f264d659ba63 else 0) else (if j = 388 then 0x800018f24e7a6a33b9fc92cfb92a4a8cdf3 else 0))) else (if j < 394 then (if j = 392 then 0x80357b721b8b210006ccb38a0a91de9b9a3 else 0) else (if j < 401 then (if j = 394 then 0x800018c63e901209d1bd8f937955be99e10 else 0) else (if j = 401 then 0x800017b49da2a6d96e249516189a369b982 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 8 (fun d => checkPair 288 orth unbiased (288 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 288 pass both released edge tests. -/
theorem checked : Rows 288 289 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 8)] (by decide +kernel)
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
end Row288

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
