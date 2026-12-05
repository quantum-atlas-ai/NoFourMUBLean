import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row108

private def orth (j : Nat) : Nat := (if j < 196 then (if j < 113 then (if j < 42 then (if j < 29 then (if j < 24 then (if j = 11 then 0x7ebff241936df56407cf6d17130bc63bb66 else 0) else (if j = 24 then 0x87fff237a554f536c577577812fbd14956f else 0)) else (if j < 30 then (if j = 29 then 0x5d401f8cbc4dd1eff90df107d495cdf2903 else 0) else (if j = 30 then 0xa72dffd3fea91f470dce70edf9592438f1 else 0))) else (if j < 85 then (if j < 60 then (if j = 42 then 0x77001f616e4e12bea4acfb4bb4e521e9558 else 0) else (if j = 60 then 0x14307ffcdbf01692fd3eeb91de29d95c860 else 0)) else (if j < 96 then (if j = 85 then 0x77fc41658d7db454bbb152951457ff3976c else 0) else (if j = 96 then 0x1df81ffce4e157248d03e255de15b64e0a6 else 0)))) else (if j < 134 then (if j < 125 then (if j < 116 then (if j = 113 then 0x34332ffd6358ee34e120bd546523f34a95f else 0) else (if j = 116 then 0x2ef93ffd265db5b3bd1af59504ef8d518cc else 0)) else (if j < 132 then (if j = 125 then 0x1ef71ffcb3e615531d9bf054eedd325ac9d else 0) else (if j = 132 then 0x46c3ffa9113b54bffccffac235e1c6e591e else 0))) else (if j < 156 then (if j < 135 then (if j = 134 then 0x4e001fb4b653d62fd0b8f6c1f51ddfddd69 else 0) else (if j = 135 then 0x81bff301a26f74444b8d6dd413ff5d4a781 else 0)) else (if j < 161 then (if j = 156 then 0x21759ffd455837f4bcadf9cf95179247d2b else 0) else (if j < 186 then (if j = 161 then 0x3bf6affd3d62eef3c957c7d5342fda5d134 else 0) else (if j = 186 then 0xc8cc43fe3b56401db7fe774e749511e1383 else 0)))))) else (if j < 278 then (if j < 248 then (if j < 209 then (if j < 205 then (if j = 196 then 0x51830f6d5d43556f5c8effc3663d6ada969 else 0) else (if j = 205 then 0x86bff3439159748515ad897563774644950 else 0)) else (if j < 218 then (if j = 209 then 0x2a75bffd295b3664f8c8ef95558fa03d8f4 else 0) else (if j = 218 then 0x913ff14b9d6ff5b511b26dfb1287815b908 else 0))) else (if j < 264 then (if j < 254 then (if j = 248 then 0x75bff145ac6874e5b7a7664fa5576f393c5 else 0) else (if j = 254 then 0x704fdd32fe9874643cdb4e0e667150c66 else 0)) else (if j < 269 then (if j = 264 then 0x80801f79384c8c9f810efb8fe42523fc0f8 else 0) else (if j < 272 then (if j = 269 then 0x69c50e557a4f10eec8f6ffcca5a93bdbd22 else 0) else (if j = 272 then 0x90bff0afaa667726957b46be32abd45ed0a else 0))))) else (if j < 335 then (if j < 282 then (if j < 280 then (if j = 278 then 0x6e3f1005a67036e55bd4540ef51ff730bc1 else 0) else (if j = 280 then 0x6ec01fed255412fee4a8ec4993b9b0ec167 else 0)) else (if j < 307 then (if j = 282 then 0x29339ffd5f59f255cca4d292559bcc39979 else 0) else (if j = 307 then 0x7afff1b9908b76b3e770484d956fbd46fd3 else 0))) else (if j < 355 then (if j < 352 then (if j = 335 then 0x33f71ffd0664b59448fee392d39fc65793a else 0) else (if j = 352 then 0xb310ffd13f10f13e141fdce2f714c4a8d4 else 0)) else (if j < 377 then (if j = 355 then 0x1ff21ffd764534d564d1e3116677b538d2a else 0) else (if j < 387 then (if j = 377 then 0x2df5effd485a71b4b508cd50d48bf04e974 else 0) else (if j = 387 then 0x3fb64fe9056471750916c258542bff4b13d else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 406 then (if j = 280 then 0x8000161612a69ce7a2188ba1a88d897b21f else 0) else (if j = 406 then 0x803ff5b70fa189684a56b3d9853d88ba1da else 0))

private theorem window0 : allNat 16 (fun d => checkPair 108 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 108 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 108 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 108 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 108 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 108 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 108 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 108 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 108 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 108 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 108 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 108 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 108 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 108 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 108 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 108 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 108 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 108 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 108 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 108 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 108 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 108 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 108 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 108 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 108 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 108 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 108. -/
theorem checked : Rows 108 109 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row108

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
