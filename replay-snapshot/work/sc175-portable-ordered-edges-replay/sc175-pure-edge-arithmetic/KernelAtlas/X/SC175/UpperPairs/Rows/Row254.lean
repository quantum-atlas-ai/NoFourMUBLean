import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row254
private def orth (j : Nat) : Nat := (if j < 320 then (if j < 293 then (if j < 285 then (if j = 262 then 0x74c343e7ff4d177433514a31786d991eb93 else 0) else (if j = 285 then 0x910194f50fded2dffd0c628dce4cc3d8de2 else 0)) else (if j < 300 then (if j = 293 then 0x634523dfff3b15b5736840b4b6d1732b7e0 else 0) else (if j = 300 then 0x7b401620e2d5587ed9034994ec44ceeb601 else 0))) else (if j < 365 then (if j < 356 then (if j = 320 then 0x9e8015e54ada904f35015d0f0f80f1d2d7f else 0) else (if j = 356 then 0x86c014d10cddd5b513aa5214dee9294776b else 0)) else (if j < 376 then (if j = 365 then 0x6f00b580e5f018f427633cd99cd4f2537ff else 0) else (if j = 376 then 0x7840150d01e614cf98f34ece9d4cb9e563b else 0))))
private def unbiased (j : Nat) : Nat := (if j < 356 then (if j < 348 then (if j = 255 then 0x8000143e67476db9523d63a51646488f20d else 0) else (if j = 348 then 0x803ff9a1be62ee378d8954a0b62a777faa4 else 0)) else (if j < 392 then (if j = 356 then 0x800016c298701e9b0150796bd63da1a15aa else 0) else (if j < 394 then (if j = 392 then 0x803ffb5deb272842ab75375c8bd5cdb39cb else 0) else (if j = 394 then 0x803ff7d6ab5065f829b6c0df29395a6c5b3 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 254 orth unbiased (254 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 254 orth unbiased (254 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 254 orth unbiased (254 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 254 orth unbiased (254 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 254 orth unbiased (254 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 254 orth unbiased (254 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 254 orth unbiased (254 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 254 orth unbiased (254 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 254 orth unbiased (254 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 10 (fun d => checkPair 254 orth unbiased (254 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 254 pass both released edge tests. -/
theorem checked : Rows 254 255 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row254

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
