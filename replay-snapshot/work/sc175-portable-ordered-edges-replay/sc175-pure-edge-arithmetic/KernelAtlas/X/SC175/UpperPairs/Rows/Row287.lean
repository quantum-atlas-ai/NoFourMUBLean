import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row287
private def orth (j : Nat) : Nat := (if j < 364 then (if j < 312 then (if j = 291 then 0x14b78ffc9bea17f4093de558bcd9cf60859 else 0) else (if j < 359 then (if j = 312 then 0x2effff5551fb1635443acd0dde9a75474b7 else 0) else (if j = 359 then 0x59c56e4d935c8d0f2ccdffd0b4a91be092f else 0))) else (if j < 381 then (if j < 374 then (if j = 364 then 0x8b0013efd94f7765c10975b9a2cb6d3619a else 0) else (if j = 374 then 0x62c17f00ff563c448105ffd3b46b754b90a else 0)) else (if j < 395 then (if j = 381 then 0x16796ffd10fed2a39ce5f00d1ec9d85648d else 0) else (if j = 395 then 0x6b401f90a665b9c47528e859338bd146101 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 381 then (if j < 330 then (if j = 297 then 0x800014ae729e2754ce436ea73779db7a232 else 0) else (if j < 373 then (if j = 330 then 0x80001995a9980b89428a921888697398644 else 0) else (if j = 373 then 0x80001936cf7194e9cd5d96a4a78d5b9d5a8 else 0))) else (if j < 396 then (if j < 395 then (if j = 381 then 0x800017f6aa6dd9f7ca1182e195c18299e84 else 0) else (if j = 395 then 0x800016595383e0a94eab7a5f06e579a0e72 else 0)) else (if j < 397 then (if j = 396 then 0x803ff83998b91f67859fb09c1a354b795c0 else 0) else (if j = 397 then 0x803ff6f67baed38d148f8d52f58a5d75f07 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 287 orth unbiased (287 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 287 orth unbiased (287 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 287 orth unbiased (287 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 287 orth unbiased (287 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 287 orth unbiased (287 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 287 orth unbiased (287 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 287 orth unbiased (287 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 9 (fun d => checkPair 287 orth unbiased (287 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 287 pass both released edge tests. -/
theorem checked : Rows 287 288 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 9)] (by decide +kernel)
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
end Row287

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
