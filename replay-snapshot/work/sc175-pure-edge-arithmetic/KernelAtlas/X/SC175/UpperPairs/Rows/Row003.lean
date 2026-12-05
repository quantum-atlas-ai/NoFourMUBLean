import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row003
private def orth (j : Nat) : Nat := (if j < 205 then (if j < 125 then (if j < 60 then (if j < 30 then (if j < 24 then (if j = 18 then 0xf43b257165ffcc9e48e53ccccf2143efd77 else 0) else (if j = 24 then 0xf6f994b143ffccffccd04e869fbcfbf05b2 else 0)) else (if j < 33 then (if j = 30 then 0x85c0140166e40f855bbb5d4f1fb95141f54 else 0) else (if j = 33 then 0xa5c19dccd3e41cc5b0f2df922ffd1650d08 else 0))) else (if j < 103 then (if j < 96 then (if j = 60 then 0x8400153522f44e14d3ab3b917e7d6747bd7 else 0) else (if j = 96 then 0x64c014493aee8fb57fa054137e354e347cd else 0)) else (if j < 113 then (if j = 103 then 0x10b395337a16d547a7a2327e7351075d7ff else 0) else (if j < 116 then (if j = 113 then 0x678015517a1bfdc503a74ecd961fd8303cd else 0) else (if j = 116 then 0x60c09609453c3ea323961d1936bb4b40bff else 0))))) else (if j < 159 then (if j < 130 then (if j < 126 then (if j = 125 then 0x72c0150cfff2931433b740552eb51049bca else 0) else (if j = 126 then 0x77c01f352ce8ccf6250dd48f5e00c848e4e else 0)) else (if j < 152 then (if j = 130 then 0x91001f94ebec16241d16decfdebc92651b3 else 0) else (if j < 156 then (if j = 152 then 0x1f92267ff420b36e7f447fab5edc0087da else 0) else (if j = 156 then 0x7d4014c169497c843b6b2a17c85b5648b50 else 0)))) else (if j < 181 then (if j < 161 then (if j = 159 then 0xf23015ae0fe68fad2ca744d64ffd1fed4b6 else 0) else (if j = 161 then 0x5842e74180307853a38247d1a4d78b41fff else 0)) else (if j < 183 then (if j = 181 then 0xf6f939b753792988b7c45f743f19c37bff else 0) else (if j < 194 then (if j = 183 then 0x7bc01f510de3cd95ad4cc391cdc88861259 else 0) else (if j = 194 then 0x117c341bfc2a52d4a7ff327dc7e11623fc0 else 0)))))) else (if j < 282 then (if j < 221 then (if j < 217 then (if j < 209 then (if j = 205 then 0xf46d947613e1cffe58b35f90fffd01edcbb else 0) else (if j = 209 then 0x6e80d535173e3ff43b97229957d78036794 else 0)) else (if j < 218 then (if j = 217 then 0x73401ed914e751854d2fe1525cbccb51e15 else 0) else (if j = 218 then 0xee2fe4edeee04c5df91471898ffd46cd527 else 0))) else (if j < 254 then (if j < 240 then (if j = 221 then 0xf3b042f7d2d1366cfdb423ff4b8f74afaa else 0) else (if j = 240 then 0x9a401fd110ef9574f0abee4c7fdce84c96f else 0)) else (if j < 256 then (if j = 254 then 0x82c013ad87ee4cc5cf965b0cae49a03abae else 0) else (if j < 272 then (if j = 256 then 0x3b2932f8a300fe8d7b8457ff2d14b44fd9 else 0) else (if j = 272 then 0xf6fa745d4dff489fc52467801fb951d7dc2 else 0))))) else (if j < 335 then (if j < 313 then (if j < 308 then (if j = 282 then 0x770013bd91353cf6035e489288439e30347 else 0) else (if j = 308 then 0xedb2950197f4122ec8843c534e94eeffd49 else 0)) else (if j < 314 then (if j = 313 then 0x7ec01f295ce9507580cef44d2d5522431d9 else 0) else (if j < 328 then (if j = 314 then 0xfff2f489fef747ce34fa558befb55aef0eb else 0) else (if j = 328 then 0x91001ec905ef58c500c0fe0fee79393f536 else 0)))) else (if j < 352 then (if j < 349 then (if j = 335 then 0x600017493f3cfa735f7e3b162503a945bb3 else 0) else (if j = 349 then 0xd34648bd3254ed723c12e3ff491583c3dd else 0)) else (if j < 361 then (if j = 352 then 0x9440151d28e45004d3cc44d1dfe13753354 else 0) else (if j < 387 then (if j = 361 then 0x6bc2347553f3cec59b704c926ce5853abff else 0) else (if j = 387 then 0x4e41e6bd1c21beb47fa448d36437f12abff else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 377 then (if j < 349 then (if j < 308 then (if j = 60 then 0x800019fe4163df36c20f955f177a4f7ada2 else 0) else (if j = 308 then 0x80001981926e63e989b6919ee72a6462a14 else 0)) else (if j < 355 then (if j = 349 then 0x8000191a14875d9739e195d7d91a4d80599 else 0) else (if j = 355 then 0x80001af2764bd66ae97fa620d6edde7d1ce else 0))) else (if j < 392 then (if j < 386 then (if j = 377 then 0x8000175aa09e5928915b8b21e8c5c18c992 else 0) else (if j = 386 then 0x800017f936b46628e163915949ae3085d76 else 0)) else (if j < 403 then (if j = 392 then 0x803e0a0d623fbff2da686bd2a927db7f108 else 0) else (if j < 405 then (if j = 403 then 0x803d0a37ff65184181fd67d4b9f5ccbc5dd else 0) else (if j = 405 then 0x803e66390fa7df5343ffaf0dc9b2d13ee30 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 3 orth unbiased (3 + (384 + d))) = true :=
  by decide +kernel

private theorem window400 : allNat 5 (fun d => checkPair 3 orth unbiased (3 + (400 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 3 pass both released edge tests. -/
theorem checked : Rows 3 4 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window384
  · exact window400
end Row003

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
