import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row131
private def orth (j : Nat) : Nat := (if j < 232 then (if j < 148 then (if j < 138 then (if j < 137 then (if j = 133 then 0x8180144f802256576fa448fb74f51d44bb9 else 0) else (if j = 137 then 0x7800139b533013c9b75e4e39121d9648bf7 else 0)) else (if j < 140 then (if j = 138 then 0xffef2209ab2fffa5ff9a464ee8c7a224794 else 0) else (if j = 140 then 0x7e7cdffd35d6922550fcd6cd1e34a864e0c else 0))) else (if j < 192 then (if j < 173 then (if j = 148 then 0xa28053e38e34951757824535c50d9c2c7ff else 0) else (if j = 173 then 0xf06fa3a9264f3ff483952c19093f5830359 else 0)) else (if j < 216 then (if j = 192 then 0x41443ea76d222248f401e0f3e604e93c1e5 else 0) else (if j < 227 then (if j = 216 then 0xe5f773852aef8ee5f3ce50c9affd6c47f99 else 0) else (if j = 227 then 0x837dcfb113d85705bcc0dc8dbffcd057586 else 0))))) else (if j < 262 then (if j < 249 then (if j < 242 then (if j = 232 then 0x81bff441c1ded25d95296ccb0db13ad619f else 0) else (if j = 242 then 0x7d7f2ffd35d6cda61911dbd01c909d5527a else 0)) else (if j < 257 then (if j = 249 then 0x9780523f3945d658c78b5c3334219e2dfff else 0) else (if j = 257 then 0xd537333956f65454ef84530f0d793f4a3ff else 0))) else (if j < 362 then (if j < 317 then (if j = 262 then 0x763ff4f61bde57bccc815318ef18f9ee4ae else 0) else (if j = 317 then 0xe13472d176e35135c7c564cb2ffd4f4475c else 0)) else (if j < 363 then (if j = 362 then 0xf7ad64596126fd857fb74dcdd717ff30368 else 0) else (if j < 372 then (if j = 363 then 0x5e41a3db3a1e578963864d3af2151361bff else 0) else (if j = 372 then 0xd6f7840d1cf1d2f57b8e4cd5fd451741fff else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j = 327 then 0x803fff82253923d6394bdd539991e4a347e else 0) else (if j = 379 then 0x800019d2ee321739c9f196e5691d6462e1a else 0))

private theorem window0 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 131 orth unbiased (131 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 5 (fun d => checkPair 131 orth unbiased (131 + (272 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 131 pass both released edge tests. -/
theorem checked : Rows 131 132 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
  · exact window160
  · exact window176
  · exact window192
  · exact window208
  · exact window224
  · exact window240
  · exact window256
  · exact window272
end Row131

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
