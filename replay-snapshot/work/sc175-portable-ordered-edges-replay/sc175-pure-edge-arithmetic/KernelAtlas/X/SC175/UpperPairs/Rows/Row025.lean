import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row025
private def orth (j : Nat) : Nat := (if j < 197 then (if j < 151 then (if j < 94 then (if j < 72 then (if j < 62 then (if j = 57 then 0xff83ef0f9e1079595e8f90d5ffd403393a else 0) else (if j = 62 then 0x19fc8efd11ffc9252d54e80a0fa9dd4c0c9 else 0)) else (if j < 83 then (if j = 72 then 0x4041adee225d8a0da8e3ffd284d515e80ef else 0) else (if j = 83 then 0xec7124811d48fe936fdc6fd6016fff44f74 else 0))) else (if j < 105 then (if j < 104 then (if j = 94 then 0x51801e19c967457dad51f31753395cf3cc7 else 0) else (if j = 104 then 0x60801e29935d0b0ef103f00b7599d1dc8e0 else 0)) else (if j < 122 then (if j = 105 then 0x820015476f2e3e5609215b36c5ebab27d64 else 0) else (if j = 122 then 0x88018ea937443c741145d85323f7ff4ad46 else 0)))) else (if j < 180 then (if j < 158 then (if j < 157 then (if j = 151 then 0x43807e5dc453432f9541ffd1e4bd39ff87d else 0) else (if j = 157 then 0xf5ad14a9366d7e92177f4c14627fff5b380 else 0)) else (if j < 168 then (if j = 158 then 0x79401e6574313f441935ee4da51bc648540 else 0) else (if j = 168 then 0xf56e741d0660bff2e7b95512a2c3c44cbdd else 0))) else (if j < 184 then (if j < 182 then (if j = 180 then 0xda38c5913f1d7ea3ffff9d54e0c39046365 else 0) else (if j = 182 then 0xea32c3c13e433ff3ffc96f8eb34b9743be1 else 0)) else (if j < 193 then (if j = 184 then 0x7100145b8d403f34a94070baa493a630909 else 0) else (if j = 193 then 0x19b18db523e3c93575f1ffcc4e3d3a55120 else 0))))) else (if j < 271 then (if j < 259 then (if j < 222 then (if j < 211 then (if j = 197 then 0x6980152fa8567b7269628eb793cf6c2c93b else 0) else (if j = 211 then 0x8f8013cfa83bbea62d024bfcf433dc35d43 else 0)) else (if j < 224 then (if j = 222 then 0x60401607ad3f3de3592190b5255f610f179 else 0) else (if j = 224 then 0xea35251d2046fff313bb6fd481c78857fa1 else 0))) else (if j < 263 then (if j < 261 then (if j = 259 then 0x7542ed456e457ff4890afc0e34db5c52d4f else 0) else (if j = 261 then 0x2a7ffe1957e40a76c539e48bfe85f03b930 else 0)) else (if j < 268 then (if j = 263 then 0x1af3ae614ef0c4f541b9ef4a3ffd544393f else 0) else (if j = 268 then 0x60401d09686b09be3582db1484b5cce70b7 else 0)))) else (if j < 359 then (if j < 291 then (if j < 275 then (if j = 271 then 0x53801db1d558cede88ccf34a36d584d0914 else 0) else (if j = 275 then 0x58023d4550407ff4b932f8d1d5d76f41118 else 0)) else (if j < 312 then (if j = 291 then 0x10f9ef04b9f30b75ad98ffce8dd1b85449c else 0) else (if j = 312 then 0x323ffe2984fe87c6c8cadcc71f263c3c925 else 0))) else (if j < 374 then (if j < 364 then (if j = 359 then 0x42479dedfe5e06ae1d1dffd6045909e94de else 0) else (if j = 364 then 0x788014f7b93aff7564d072fa64739c18975 else 0)) else (if j < 381 then (if j = 374 then 0x5d86fcbd4c47fef4bd48ffd24593125351a else 0) else (if j < 395 then (if j = 381 then 0x21789e9945ffc7257547fa477ec1be500f2 else 0) else (if j = 395 then 0x62826dbce84cfff47d58f515a47792494ff else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 364 then (if j = 330 then 0x80001909d299cc48f2847998d865ed92a3d else 0) else (if j < 373 then (if j = 364 then 0x800016e1c99e1d29e9bb6b1aa7e22298a2e else 0) else (if j = 373 then 0x80001792bc8b958a494870a2d951ef835c1 else 0))) else (if j < 397 then (if j = 386 then 0x803ff3658cc22d38c58f9318b42246bc5ea else 0) else (if j < 407 then (if j = 397 then 0x803ff86a82b30ecc5c956f14d66ae95f6f7 else 0) else (if j = 407 then 0x803ff5bb1283215b20979f1b9bb2263e5bf else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 25 orth unbiased (25 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 15 (fun d => checkPair 25 orth unbiased (25 + (368 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 25 pass both released edge tests. -/
theorem checked : Rows 25 26 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 15)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window288
  · exact window304
  · exact window320
  · exact window336
  · exact window352
  · exact window368
end Row025

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
