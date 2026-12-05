import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row029

private def orth (j : Nat) : Nat := (if j < 146 then (if j < 98 then (if j < 61 then (if j < 20 then (if j < 17 then (if j = 8 then 0x12f3c3638c6358921fff383eb3f8ee62bbe else 0) else (if j = 17 then 0x2cf4fdcc9a82612007d7cf5384b4b17dbb6 else 0)) else (if j < 48 then (if j = 20 then 0x700017535b483834890b2ef494cf5c661d4 else 0) else (if j = 48 then 0xe975743d46ffcc9f25196199cde928e9099 else 0))) else (if j < 81 then (if j < 74 then (if j = 61 then 0x9cc01d9d584b203ef055cecd96e881f9dca else 0) else (if j = 74 then 0x6e8015db684e561f64ae3dbbf4c4eee29a2 else 0)) else (if j < 89 then (if j = 81 then 0x88c01633b14a171ef86c35b6c588dffd189 else 0) else (if j = 89 then 0x2bb323e34c54567417ff41768275ab86334 else 0)))) else (if j < 129 then (if j < 106 then (if j < 101 then (if j = 98 then 0xcb79a60152ffd54e54474ea70dc4d8cb4e0 else 0) else (if j = 101 then 0x62401877705075d2992f5478445bc73d559 else 0)) else (if j < 108 then (if j = 106 then 0x14b442f3586dd5737bff3e7bf2ed825eb92 else 0) else (if j = 108 then 0xa2c01f107d495cdf2903f8cbc4dd1eff90d else 0))) else (if j < 137 then (if j < 133 then (if j = 129 then 0xdff384e53fffce0f28e054613d3d12e849a else 0) else (if j = 133 then 0x7ec065eb6532d8cfe4d12dbff5d4ebda183 else 0)) else (if j < 140 then (if j = 137 then 0x7ec0154b895551bf7cd63cbd14413ae7955 else 0) else (if j < 143 then (if j = 140 then 0x584017ff8c4f7a616d3544ff9347ab44966 else 0) else (if j = 143 then 0xa2c06ead11429cfec8b8dccfe6cc85ffd59 else 0)))))) else (if j < 242 then (if j < 216 then (if j < 153 then (if j < 148 then (if j = 146 then 0x83401d696a5597be90c7cd57063c93e01b8 else 0) else (if j = 148 then 0x9e4015db9847d5fed0c02cb7162d1ff5d5c else 0)) else (if j < 198 then (if j = 153 then 0x2a7445934e4d18c23bff2af744f133707b1 else 0) else (if j = 198 then 0x3e3844f718345be477ff3f7083317fa2f25 else 0))) else (if j < 227 then (if j < 219 then (if j = 216 then 0xe67a15b120ffce5fdc9a389eeeb110e80d4 else 0) else (if j = 219 then 0x7c001dbd2253d7bf20dde697349cd1ded81 else 0)) else (if j < 241 then (if j = 227 then 0x684016d3515bb5a31d6d4df7d3cb725ed6e else 0) else (if j = 241 then 0x99401ded10475ededcb4eb0d05b4e8ec97d else 0)))) else (if j < 334 then (if j < 249 then (if j < 246 then (if j = 242 then 0x47c019ef863578d284fb44ffb483b222997 else 0) else (if j = 246 then 0x78001e715c4d548f40bbd21e05ec31e9986 else 0)) else (if j < 317 then (if j = 249 then 0x92001487a247962ee5044af7551d0ffb51e else 0) else (if j = 317 then 0xeb73a4acf9ffd06f61004c574f08e7f24e9 else 0))) else (if j < 360 then (if j < 347 then (if j = 334 then 0x1ab0934b586818f313e33e3ff30d6466f47 else 0) else (if j = 347 then 0x2230047f575b98525fff33fd53ed496b76c else 0)) else (if j < 363 then (if j = 360 then 0x23b9d4a36e4b9902b7ff3476e45d0178bc6 else 0) else (if j < 378 then (if j = 363 then 0x69c3e53f174e16bf8d13467ff4bd2fc2980 else 0) else (if j = 378 then 0x357564f73d415973afff3537a3298a8ff1e else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j < 348 then (if j = 255 then 0x800014422471ae76be70685eb88e676c639 else 0) else (if j < 363 then (if j = 348 then 0x803ff91d7201b37b6e2f50e308728d7d5ef else 0) else (if j = 363 then 0x8000169e429023f456838392b9adb788286 else 0))) else (if j < 401 then (if j < 378 then (if j = 365 then 0x803ff43a042dab881f793ddc9c4c26c0705 else 0) else (if j = 378 then 0x80001aadf29521c709308157aa49cf8121b else 0)) else (if j < 402 then (if j = 401 then 0x803ff6653898e7d3e7554e59cb11c3bf1a8 else 0) else (if j = 402 then 0x80001337278d886dd1dc6c60496a13841ce else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 29 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 29 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 29 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 29 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 29 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 29 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 29 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 29 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 29 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 29 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 29 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 29 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 29 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 29 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 29 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 29 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 29 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 29 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 29 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 29 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 29 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 29 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 29 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 29 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 29 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 29 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 29. -/
theorem checked : Rows 29 30 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row029

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
