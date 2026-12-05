import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row356

private def orth (j : Nat) : Nat := (if j < 205 then (if j < 116 then (if j < 60 then (if j < 30 then (if j < 24 then (if j = 18 then 0xdbb74638d3e10f7ffd24478b4db540dc611 else 0) else (if j = 24 then 0xd4b3e598eadb908ffd3b5b491d9528d262c else 0)) else (if j < 33 then (if j = 30 then 0x7ac015912ce454c433874d93ff5d0859f44 else 0) else (if j = 33 then 0xaa00ec20c6d7e8e4dd0ed318bffd3b6c83e else 0))) else (if j < 103 then (if j < 96 then (if j = 60 then 0x7b001688edf254438b822dd5dded275d7d5 else 0) else (if j = 96 then 0x5a4015fcf8f513c4536542984dd4f9503c4 else 0)) else (if j < 113 then (if j = 103 then 0x22f8c57fff25982423822a3c863903513bb else 0) else (if j = 113 then 0x4d0118c56d0e78949f795fd1228fcb40bff else 0)))) else (if j < 159 then (if j < 126 then (if j < 125 then (if j = 116 then 0x4d8448f5693f36131b36305db3eb0f577ff else 0) else (if j = 125 then 0x6a0016b0c1f457f30b8131598e34ce60fc4 else 0)) else (if j < 130 then (if j = 126 then 0x78801ddd26e455a4f939d6941db0ce5a9c1 else 0) else (if j = 130 then 0x92401e44f0e05f133541d9d5ee5ca078922 else 0))) else (if j < 181 then (if j < 161 then (if j = 159 then 0xee31b5cd46e58f0ffcc13f10dfe103ee543 else 0) else (if j = 161 then 0x4546ca7d903230137f2a5d5721df44583ff else 0)) else (if j < 194 then (if j = 181 then 0x1db473c7ff3d1495a36a3b75d65d92327c3 else 0) else (if j = 194 then 0x39f9c523ff461882df6133f52a694e3a30e else 0))))) else (if j < 282 then (if j < 221 then (if j < 217 then (if j < 209 then (if j = 205 then 0xe76dd4d56fdc4fdffcee5e4daf48ffe5149 else 0) else (if j = 209 then 0x554017d911347d03a76f25dca4cf85463cf else 0)) else (if j < 218 then (if j = 217 then 0x73001da907e35934016ee018bc30c36698d else 0) else (if j = 218 then 0xdfef64f556d88d5ffd376e078f353cca59e else 0))) else (if j < 254 then (if j < 240 then (if j = 221 then 0x27bee523ff3618136388323d2814fc47349 else 0) else (if j = 240 then 0x9e401e5d20e3601408b8e9913fd110628b8 else 0)) else (if j < 256 then (if j = 254 then 0x794015214dee9294776b4d10cddd5b513aa else 0) else (if j = 256 then 0x15f793cfff349395bb94393e459d3e3fb95 else 0)))) else (if j < 328 then (if j < 313 then (if j < 308 then (if j = 282 then 0x5dc017196c2b78854b485215a4fba043374 else 0) else (if j = 308 then 0xe1f225811ce5920ffcd0458f5de4faeb9d4 else 0)) else (if j < 314 then (if j = 313 then 0x81001df557e319f438f3f4523d113158536 else 0) else (if j = 314 then 0xeef1a5216ae68a5ffd105689aedd47e3581 else 0))) else (if j < 349 then (if j < 335 then (if j = 328 then 0x94401d6d07e2e333f4e4f595be41575b879 else 0) else (if j = 335 then 0x46c01aa1323d3532734345dbc147845bfe9 else 0)) else (if j < 352 then (if j = 349 then 0x2776d503ff395364c3762d7a1759723bb75 else 0) else (if j < 361 then (if j = 352 then 0x89801668f4dfd653b3a139962f610164b4d else 0) else (if j = 361 then 0x658315dd1ff393c49b3a45d4cc555a4bfff else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 377 then (if j < 349 then (if j < 254 then (if j = 60 then 0x8000196254635e477a0574e7573df6a954e else 0) else (if j < 296 then (if j = 254 then 0x80001796bd63da1a15aa6c298701e9b0150 else 0) else (if j = 296 then 0x800014b1f9696968b6735ba506923b9d5ee else 0))) else (if j < 353 then (if j = 349 then 0x8000194de57c1d987de179204799f1ad18c else 0) else (if j < 355 then (if j = 353 then 0x803ff8a9f36e6895da2ca0dfea7d5691944 else 0) else (if j = 355 then 0x800019de7c5e177aad738fe5e799849a192 else 0)))) else (if j < 387 then (if j < 385 then (if j = 377 then 0x800016669ca4dae8a561716629e587a2d4f else 0) else (if j < 386 then (if j = 385 then 0x803803af1fd800186e7b9e106d4a527a0f6 else 0) else (if j = 386 then 0x800018352da663f99d8984dd683204a0984 else 0))) else (if j < 403 then (if j < 392 then (if j = 387 then 0x800014a5cdb1a4579a1961e58a8d8cae53a else 0) else (if j = 392 then 0x803dda218e34fff2fa5a4bd8194fdf938d0 else 0)) else (if j < 407 then (if j = 403 then 0x803ff9fbd558de21222147167b29f3bbdd1 else 0) else (if j = 407 then 0x803aba5eaf67de1ce8019bded8d5a3c8caa else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 356 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 356 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 356 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 356 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 356 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 356 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 356 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 356 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 356 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 356 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 356 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 356 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 356 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 356 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 356 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 356 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 356 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 356 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 356 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 356 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 356 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 356 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 356 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 356 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 356 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 356 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 356. -/
theorem checked : Rows 356 357 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row356

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
