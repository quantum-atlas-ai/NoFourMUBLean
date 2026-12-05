import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row209
private def orth (j : Nat) : Nat := (if j < 293 then (if j < 244 then (if j < 239 then (if j < 232 then (if j = 219 then 0xea353ffd09613c82dcf5fc92a397cf56cd4 else 0) else (if j = 232 then 0x747ffec5a050904efca9f7c6d5957be254c else 0)) else (if j < 241 then (if j = 239 then 0x5300118e607c41fe2fa2794ca32d90e4366 else 0) else (if j = 241 then 0xdaf8cffd544dbbf344e7fd4c949bd551102 else 0))) else (if j < 255 then (if j < 246 then (if j = 244 then 0x7b3d1df99e4fcd9f1108ffcbe5e153e0cf6 else 0) else (if j = 246 then 0xe0b43fdd0b6537c39509db96f42bff4a4f1 else 0)) else (if j < 262 then (if j = 255 then 0xc8f3efad3b517344c92ec01434fbff4915d else 0) else (if j < 283 then (if j = 262 then 0x867f2ed17657488f551cffd0d3d948f44e4 else 0) else (if j = 283 then 0x4788a005e1a58f6e52fd6d8d23a5d6d1b73 else 0))))) else (if j < 360 then (if j < 347 then (if j < 334 then (if j = 293 then 0x81fffeb92452cd7fe115f587f539dbe80e0 else 0) else (if j = 334 then 0x773ffe3dabe1124544cecbcbee76055152d else 0)) else (if j < 356 then (if j = 347 then 0x7dfffe8d61ec547470e7d48c8dca2e604c5 else 0) else (if j = 356 then 0xaac0125dca4cf85463cf7d911347d03a76f else 0))) else (if j < 378 then (if j < 363 then (if j = 360 then 0x86bffea8fdd193e42dc9dd558e21595a0e9 else 0) else (if j = 363 then 0xf7f27133a261fc2509885f3ff267d3544c8 else 0)) else (if j < 385 then (if j = 378 then 0x81fffef951ed4f03cd59f40bce79905c4d5 else 0) else (if j < 398 then (if j = 385 then 0x8992077b8a660019ba91b9a476b125d1cbc else 0) else (if j = 398 then 0xd3b9ff1cf94dbff4c8daf90e35cfa839538 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j = 378 then 0x800018d2646da2f6e1cb7a9d66b5fe90255 else 0) else (if j < 402 then (if j = 393 then 0x803ffafd3f9b7613f5378452e631fa7a752 else 0) else (if j = 402 then 0x8000171a295c917ca25f92d494ee639de57 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 209 orth unbiased (209 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 209 orth unbiased (209 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 209 orth unbiased (209 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 209 orth unbiased (209 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 209 orth unbiased (209 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 209 orth unbiased (209 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 209 orth unbiased (209 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 209 orth unbiased (209 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 209 orth unbiased (209 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 209 orth unbiased (209 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 209 orth unbiased (209 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 209 orth unbiased (209 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 7 (fun d => checkPair 209 orth unbiased (209 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 209 pass both released edge tests. -/
theorem checked : Rows 209 210 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 7)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row209

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
