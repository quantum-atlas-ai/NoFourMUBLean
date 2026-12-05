import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row221
private def orth (j : Nat) : Nat := (if j < 346 then (if j < 300 then (if j < 242 then (if j = 227 then 0x787ffded0d6c0f6ce199d461852944cd8d4 else 0) else (if j < 285 then (if j = 242 then 0x7e3ffee9024d9a7dacfdd8577684e2e9cfd else 0) else (if j = 285 then 0xd03c93cbff40cd5e9d905bfcb2fd26f7d02 else 0))) else (if j < 334 then (if j < 320 then (if j = 300 then 0xd477c4cbf634115df1774476f5892bffcf5 else 0) else (if j = 320 then 0xc7bff39bfa4e4a9ea995563cb36582f5caa else 0)) else (if j < 343 then (if j = 334 then 0x7ebde5b89bd6103cee60554b1e1526ffd51 else 0) else (if j = 343 then 0xad4445eb86313f13e95022bff4636c5f177 else 0)))) else (if j < 360 then (if j < 347 then (if j = 346 then 0xc045c42b863abff4916315bb44635484d78 else 0) else (if j < 356 then (if j = 347 then 0x78fff5f4dfcc4c3cfe705c4d5d9153f991d else 0) else (if j = 356 then 0xd8bee323d2814fc47349523ff3618136388 else 0))) else (if j < 376 then (if j < 362 then (if j = 360 then 0x7e7ff5c0b4f30fce05935a5c4dcd0debca3 else 0) else (if j = 362 then 0x81c0d67bb83cfff1cd46477dc3a7f54c4f8 else 0)) else (if j < 399 then (if j = 376 then 0xd576250bf945127db51d52b5e41cf9ffd59 else 0) else (if j = 399 then 0xdd3c4493f4384dbf51583b3ff4513ef44f2 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 378 then (if j = 365 then 0x800018c17d4d2cf8523c915b683e688a166 else 0) else (if j < 391 then (if j = 378 then 0x80001aeab376e314796991e9562ea45599f else 0) else (if j = 391 then 0x800018fa9a16ec192dc19563068dcd78e27 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 221 orth unbiased (221 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 221 orth unbiased (221 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 221 orth unbiased (221 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 221 orth unbiased (221 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 221 orth unbiased (221 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 221 orth unbiased (221 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 221 orth unbiased (221 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 221 orth unbiased (221 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 221 orth unbiased (221 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 221 orth unbiased (221 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 221 orth unbiased (221 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 11 (fun d => checkPair 221 orth unbiased (221 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 221 pass both released edge tests. -/
theorem checked : Rows 221 222 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row221

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
