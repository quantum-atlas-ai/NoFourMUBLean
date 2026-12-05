import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row230
private def orth (j : Nat) : Nat := (if j < 271 then (if j < 267 then (if j < 265 then (if j = 236 then 0x8d4014f5c72879e4b78f4a0b88079243380 else 0) else (if j = 265 then 0x8300156530ff10a42368420fce053d593da else 0)) else (if j < 268 then (if j = 267 then 0xb083c69dab36b9437f613257b62b28437ff else 0) else (if j < 270 then (if j = 268 then 0x11ea845e1edb8f1db8fc66ce7ffd18e24de else 0) else (if j = 270 then 0x72801ee0e1f11893f11edc90cfac8b61189 else 0)))) else (if j < 321 then (if j < 297 then (if j = 271 then 0x1b7413cd4af34d0f4d536d801e6d5fd7def else 0) else (if j < 304 then (if j = 297 then 0x10f053ad91f08e8f4d076804cffcffded9a else 0) else (if j = 304 then 0x98801f2178e2c9d50956dfcd0c64c558a71 else 0))) else (if j < 354 then (if j = 321 then 0x97401459d632bb14977536d218a7373c3b4 else 0) else (if j < 359 then (if j = 354 then 0xb6479791982c3783db66489424e760413ff else 0) else (if j = 359 then 0x1035c4f93fffd12f08b031cfaebcf3fe5a3 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 359 then (if j < 353 then (if j = 330 then 0x800019a9be9d559859f3949639922391d7d else 0) else (if j < 354 then (if j = 353 then 0x800018ba6da55847ed518f9e7999b094573 else 0) else (if j = 354 then 0x800016eda6aadbf76a5b8adcf9e1c796d6c else 0))) else (if j < 404 then (if j < 398 then (if j = 359 then 0x80001ad9825e25f88dcc969af7e24e6edf6 else 0) else (if j = 398 then 0x8038481df16b1b4ffca95ed755ee21d7618 else 0)) else (if j < 406 then (if j = 404 then 0x803ff9da3c6a89bd19c36e8f88933b6864e else 0) else (if j = 406 then 0x803ab8baba9b001cd9743d28698530a3a67 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 230 orth unbiased (230 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 230 orth unbiased (230 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 230 orth unbiased (230 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 230 orth unbiased (230 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 230 orth unbiased (230 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 230 orth unbiased (230 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 230 orth unbiased (230 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 230 orth unbiased (230 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 230 orth unbiased (230 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 230 orth unbiased (230 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 230 orth unbiased (230 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 2 (fun d => checkPair 230 orth unbiased (230 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 230 pass both released edge tests. -/
theorem checked : Rows 230 231 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 2)] (by decide +kernel)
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
end Row230

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
