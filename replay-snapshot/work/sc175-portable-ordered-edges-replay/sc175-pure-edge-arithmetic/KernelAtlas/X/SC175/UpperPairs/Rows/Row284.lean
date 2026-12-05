import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row284
private def orth (j : Nat) : Nat := (if j < 343 then (if j < 317 then (if j < 300 then (if j = 285 then 0xf73a3ffd6135d3aee0d7e2c905813ff9162 else 0) else (if j = 300 then 0xfdef4f45c8288cefb10bffccb658c0fc0f0 else 0)) else (if j < 320 then (if j = 317 then 0x74411e6934ffd26554b7d60ffe71fc4dcda else 0) else (if j < 334 then (if j = 320 then 0xedfd8fecd13f139ffd00efc49579d9eed06 else 0) else (if j = 334 then 0x82c01469eb27729513f1a91513e71a3d703 else 0)))) else (if j < 360 then (if j < 346 then (if j = 343 then 0x83c01f3d773eb64620d4ea4c761b9441172 else 0) else (if j < 347 then (if j = 346 then 0x8c801f25374ef744ed16f010c4e78954d1e else 0) else (if j = 347 then 0x7340136dca4574553fb27ed0b51b513eb6a else 0))) else (if j < 362 then (if j = 360 then 0x5843f2e5655776747fff649773e7bf3476d else 0) else (if j < 399 then (if j = 362 then 0x65875f4d6b477046211ab6532563ff4857d else 0) else (if j = 399 then 0xfbf4bfc9762ad2cfecc6ffc3169169e911f else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 372 then (if j < 346 then (if j = 327 then 0x803ffbb22fad98135dd8abc77bddef40af2 else 0) else (if j = 346 then 0x800017d208a915f7064073dfea1d7779e4d else 0)) else (if j < 379 then (if j = 372 then 0x8000174df53028d886ca71de2835b97c6a0 else 0) else (if j = 379 then 0x80058b025600678b898e8bd6e65a379264d else 0))) else (if j < 399 then (if j < 392 then (if j = 391 then 0x80001ac6573139957d3d8b62f9620968d9f else 0) else (if j = 392 then 0x803ff78e946521b43ecca5d657bd7bbe5a1 else 0)) else (if j < 403 then (if j = 399 then 0x800017de3f76615572817722b991b766a44 else 0) else (if j = 403 then 0x803b468efc8293a1a3b68acd2841057c3ff else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 284 orth unbiased (284 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 284 orth unbiased (284 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 284 orth unbiased (284 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 284 orth unbiased (284 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 284 orth unbiased (284 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 284 orth unbiased (284 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 284 orth unbiased (284 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 12 (fun d => checkPair 284 orth unbiased (284 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 284 pass both released edge tests. -/
theorem checked : Rows 284 285 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 12)] (by decide +kernel)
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
end Row284

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
