import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row033
private def orth (j : Nat) : Nat := (if j < 137 then (if j < 81 then (if j < 48 then (if j < 37 then (if j = 34 then 0x82fee33b2f3f7479a15823b19587ff4e1c1 else 0) else (if j < 39 then (if j = 37 then 0x867ff2e76b5434b875242d37648fb8505ba else 0) else (if j = 39 then 0x3bfc5e75b4437b5508abffcfd72f562e92a else 0))) else (if j < 52 then (if j = 48 then 0x863de3a1c23a35e44bff8cd053cf4948f68 else 0) else (if j < 74 then (if j = 52 then 0x50819dfd02ffd525c4bcc190ddb25d528db else 0) else (if j = 74 then 0x323e7eaa3b4f103d787effce95cca2e0d80 else 0)))) else (if j < 115 then (if j < 98 then (if j = 81 then 0x28f9de8a5f4acaee4495ffd2054472f0d5b else 0) else (if j < 101 then (if j = 98 then 0x7dfca3798a5cb5035fff6856e2fbd646f41 else 0) else (if j = 101 then 0x36b99f658a447704f8ded5d035b3ff38959 else 0))) else (if j < 129 then (if j = 115 then 0x7af96005e68fd0bd9b68760e34959ac6f6b else 0) else (if j < 133 then (if j = 129 then 0x8dbb34099f3d72f4f3ff839843935b3cb3d else 0) else (if j = 133 then 0x2afa3e063239101ef0adffc8879ccedf148 else 0))))) else (if j < 242 then (if j < 207 then (if j < 140 then (if j = 137 then 0x117d4ffdc2400cdfa887fe85e52932fb93e else 0) else (if j < 148 then (if j = 140 then 0x36fbafc19c3f7694c8dcd9ca555bff46d84 else 0) else (if j = 148 then 0x24b3edb60952c83e7120ffd1d5c0e2e0910 else 0))) else (if j < 216 then (if j = 207 then 0x5804bd9976ffd125bca5cacace062b5791f else 0) else (if j < 227 then (if j = 216 then 0x847ff3d1ae4db383dff96d95c36fa04675a else 0) else (if j = 227 then 0x26be9ffd6146faa41cd4f04e149ffb4412d else 0)))) else (if j < 285 then (if j < 249 then (if j = 242 then 0x41be2fe1c1323995d073e38b4687ff27581 else 0) else (if j < 257 then (if j = 249 then 0x1db8ce5a0a46865ed92bf31684fc96ffcf8 else 0) else (if j = 257 then 0x837da2bd9e57b72397ff65d04407c046b8a else 0))) else (if j < 356 then (if j < 300 then (if j = 285 then 0x7ebff3bf6451f6b6b94d5e7644af7440583 else 0) else (if j = 300 then 0x8f3ff55b072fb5c8f14d4071070f74401b9 else 0)) else (if j < 372 then (if j = 356 then 0x5600ed318bffd3b6c83ec20c6d7e8e4dd0e else 0) else (if j = 372 then 0x8bfad2b177533574efff5b95b45fd839b62 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j < 376 then (if j < 365 then (if j = 162 then 0x803ff7be4178dfc971966d62a8de2458265 else 0) else (if j = 365 then 0x800017463f22aa7742ef6e5e87b9bd812af else 0)) else (if j < 392 then (if j = 376 then 0x8000185562a15c6a65a48b15d9598094650 else 0) else (if j = 392 then 0x803ffd65084dd336679c67ab481a6654def else 0))) else (if j < 401 then (if j < 398 then (if j = 393 then 0x803ca9a1af5b7ff29dd5a95aeb45b9575c5 else 0) else (if j = 398 then 0x803b526e5caf6bbe40018fd3bcbc7caca29 else 0)) else (if j < 406 then (if j = 401 then 0x803ff520a0dd556a62b47f8da6ca6d7ff09 else 0) else (if j = 406 then 0x8037d66da4ffca59adb1505c0e8e0950212 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 33 orth unbiased (33 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 7 (fun d => checkPair 33 orth unbiased (33 + (368 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 33 pass both released edge tests. -/
theorem checked : Rows 33 34 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 7)] (by decide +kernel)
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
end Row033

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
