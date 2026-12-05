import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row254

private def orth (j : Nat) : Nat := (if j < 146 then (if j < 52 then (if j < 34 then (if j < 20 then (if j < 10 then (if j = 3 then 0x7d4015b0cae49a03abae3ad87ee4cc5cf96 else 0) else (if j = 10 then 0x7c80148925e1cf0ff146684a4d0d06d3227 else 0)) else (if j < 28 then (if j = 20 then 0x7958349c53b9f253d6169d840b9c65b9a else 0) else (if j = 28 then 0x658015c8cee454b49bbf30572e7125527c4 else 0))) else (if j < 39 then (if j < 37 then (if j = 34 then 0x6a8047142fc899dffd4f58500b6ca7cc6ed else 0) else (if j = 37 then 0x6e4085b8b7e291dffd35568bbce0e1cd29e else 0)) else (if j < 50 then (if j = 39 then 0x77cd5f0a547ff632bff059bb6b79845bd3 else 0) else (if j = 50 then 0x63c1d387ff3a9485e3764079e5f56430fbe else 0)))) else (if j < 108 then (if j < 73 then (if j < 61 then (if j = 52 then 0x8100155cbbebd5b4eba942d88e70f943fc9 else 0) else (if j = 61 then 0xfbfaeffca8f997c484d5e8925ffc1f6059a else 0)) else (if j < 101 then (if j = 73 then 0x880153f7ff4957a3f7694b7688f1572633f else 0) else (if j = 101 then 0x4741840de27f9a45fc1431632d7ff41fd7 else 0))) else (if j < 140 then (if j < 121 then (if j = 108 then 0xfff04db4e0e667150c66fdd32fe9874643c else 0) else (if j = 121 then 0x810015f113e4116f5cf346d05e18f4e05e5 else 0)) else (if j < 143 then (if j = 140 then 0x7a0820ff38f5131ffd441252cfee587c9 else 0) else (if j = 143 then 0xfff90e34b4eb6134d8caee54afe0d15c8c1 else 0))))) else (if j < 246 then (if j < 232 then (if j < 219 then (if j < 207 then (if j = 146 then 0xebedfd90e2d1a3054cf1c9d4cffcc5760f1 else 0) else (if j = 207 then 0x7b0014d50cde16044bd441539fe10e59f55 else 0)) else (if j < 227 then (if j = 219 then 0xf168ed44e5d3e72574abdb549ffd376108f else 0) else (if j = 227 then 0xaf299b9283d3153bb73499a51ef62567ff else 0))) else (if j < 242 then (if j < 241 then (if j = 232 then 0x6f804463ff2dd744cb8c3afd068cf745797 else 0) else (if j = 241 then 0xff31fef8f1e921e47471fa902ffcfe584b5 else 0)) else (if j < 244 then (if j = 242 then 0x1b7b9598ff3c79f503cb3a53765fff46333 else 0) else (if j = 244 then 0x7e42f47bff4159638b6541741919402cf82 else 0)))) else (if j < 300 then (if j < 285 then (if j < 262 then (if j = 246 then 0xf42d0c5082d8e785b920c899effce76d0a6 else 0) else (if j = 262 then 0x74c343e7ff4d177433514a31786d991eb93 else 0)) else (if j < 293 then (if j = 285 then 0x910194f50fded2dffd0c628dce4cc3d8de2 else 0) else (if j = 293 then 0x634523dfff3b15b5736840b4b6d1732b7e0 else 0))) else (if j < 356 then (if j < 320 then (if j = 300 then 0x7b401620e2d5587ed9034994ec44ceeb601 else 0) else (if j = 320 then 0x9e8015e54ada904f35015d0f0f80f1d2d7f else 0)) else (if j < 365 then (if j = 356 then 0x86c014d10cddd5b513aa5214dee9294776b else 0) else (if j < 376 then (if j = 365 then 0x6f00b580e5f018f427633cd99cd4f2537ff else 0) else (if j = 376 then 0x7840150d01e614cf98f34ece9d4cb9e563b else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 356 then (if j < 348 then (if j = 255 then 0x8000143e67476db9523d63a51646488f20d else 0) else (if j = 348 then 0x803ff9a1be62ee378d8954a0b62a777faa4 else 0)) else (if j < 392 then (if j = 356 then 0x800016c298701e9b0150796bd63da1a15aa else 0) else (if j < 394 then (if j = 392 then 0x803ffb5deb272842ab75375c8bd5cdb39cb else 0) else (if j = 394 then 0x803ff7d6ab5065f829b6c0df29395a6c5b3 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 254 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 254 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 254 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 254 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 254 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 254 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 254 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 254 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 254 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 254 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 254 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 254 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 254 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 254 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 254 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 254 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 254 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 254 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 254 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 254 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 254 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 254 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 254 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 254 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 254 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 254 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 254. -/
theorem checked : Rows 254 255 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row254

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
