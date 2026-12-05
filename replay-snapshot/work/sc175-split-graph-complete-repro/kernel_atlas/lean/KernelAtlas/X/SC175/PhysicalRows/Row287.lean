import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row287

private def orth (j : Nat) : Nat := (if j < 184 then (if j < 105 then (if j < 72 then (if j < 57 then (if j < 22 then (if j = 5 then 0xcef8737a3073001d23dc728fc3f571e7b2e else 0) else (if j = 22 then 0x74c01f391e62b7734d40eb56039b9f59109 else 0)) else (if j < 62 then (if j = 57 then 0xfb6affcc4dd13b45578e316df053b484eb else 0) else (if j = 62 then 0x1b7a8ffce8f596d38cf4d2130eb9ff58879 else 0))) else (if j < 94 then (if j < 83 then (if j = 72 then 0x5f818ea18459d0ef2497ffcbd52122e0559 else 0) else (if j = 83 then 0xe8ef624d6e7a753413c057d7535fff3bf68 else 0)) else (if j < 104 then (if j = 94 then 0x71801ed51f634edf44e0f58ea3a97fe7d37 else 0) else (if j = 104 then 0x80817f11154f544ffca8f2c215c9f1d495f else 0)))) else (if j < 158 then (if j < 151 then (if j < 122 then (if j = 105 then 0x948014577f47b4c6ad5861f5843b764418d else 0) else (if j = 122 then 0x91042f7928637334312ec516b39fff4e961 else 0)) else (if j < 157 then (if j = 151 then 0x65c1ceb541508e9ffce8f84b155165ea90a else 0) else (if j = 157 then 0xf0eb93597ba4742297383695d473ff50f6b else 0))) else (if j < 168 then (if j < 164 then (if j = 158 then 0x83c01fd9594f3604190fded1045fe849550 else 0) else (if j = 164 then 0xc171f48a2760401d93d06e14b37969e272e else 0)) else (if j < 180 then (if j = 168 then 0xfdee71b12e94f83313cc3613142bf63e3ff else 0) else (if j < 182 then (if j = 180 then 0xdcb792e57a55b6145fff7dd7528b943a775 else 0) else (if j = 182 then 0xef7250e1637738e46fdf514f44d7b537bff else 0)))))) else (if j < 271 then (if j < 224 then (if j < 197 then (if j < 193 then (if j = 184 then 0x83c0131fa75b76c52172753a32e36a4d532 else 0) else (if j = 193 then 0x8f2af6cd9eb51339da4ffd2fe44ff61cbb else 0)) else (if j < 211 then (if j = 197 then 0x7f4013d7c170f15329a89177c1cf1554168 else 0) else (if j = 211 then 0xa1c01287d452f7e66d274ffd1287c749d61 else 0))) else (if j < 263 then (if j < 259 then (if j = 224 then 0xfff832892e82f9728feb47d592b3e2423f1 else 0) else (if j = 259 then 0x7f001f253b5bba7438daf750e3c78b51d52 else 0)) else (if j < 268 then (if j = 263 then 0xf341fd10bf18f538964e7502ffd394fcea else 0) else (if j = 268 then 0x81c01e14af63d37fd112e248b51606dcd2f else 0)))) else (if j < 359 then (if j < 291 then (if j < 275 then (if j = 271 then 0x7340eedd484bd53ffc7ff74196d195cf186 else 0) else (if j = 275 then 0x5e801f253c59f704b8f4f01624ef7c42d1c else 0)) else (if j < 312 then (if j = 291 then 0x14b78ffc9bea17f4093de558bcd9cf60859 else 0) else (if j = 312 then 0x2effff5551fb1635443acd0dde9a75474b7 else 0))) else (if j < 374 then (if j < 364 then (if j = 359 then 0x59c56e4d935c8d0f2ccdffd0b4a91be092f else 0) else (if j = 364 then 0x8b0013efd94f7765c10975b9a2cb6d3619a else 0)) else (if j < 381 then (if j = 374 then 0x62c17f00ff563c448105ffd3b46b754b90a else 0) else (if j < 395 then (if j = 381 then 0x16796ffd10fed2a39ce5f00d1ec9d85648d else 0) else (if j = 395 then 0x6b401f90a665b9c47528e859338bd146101 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 381 then (if j < 330 then (if j = 297 then 0x800014ae729e2754ce436ea73779db7a232 else 0) else (if j < 373 then (if j = 330 then 0x80001995a9980b89428a921888697398644 else 0) else (if j = 373 then 0x80001936cf7194e9cd5d96a4a78d5b9d5a8 else 0))) else (if j < 396 then (if j < 395 then (if j = 381 then 0x800017f6aa6dd9f7ca1182e195c18299e84 else 0) else (if j = 395 then 0x800016595383e0a94eab7a5f06e579a0e72 else 0)) else (if j < 397 then (if j = 396 then 0x803ff83998b91f67859fb09c1a354b795c0 else 0) else (if j = 397 then 0x803ff6f67baed38d148f8d52f58a5d75f07 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 287 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 287 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 287 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 287 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 287 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 287 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 287 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 287 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 287 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 287 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 287 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 287 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 287 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 287 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 287 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 287 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 287 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 287 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 287 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 287 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 287 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 287 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 287 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 287 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 287 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 287 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 287. -/
theorem checked : Rows 287 288 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row287

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
