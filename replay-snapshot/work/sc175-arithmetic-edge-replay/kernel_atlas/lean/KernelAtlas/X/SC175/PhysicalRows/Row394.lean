import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row394

private def orth (j : Nat) : Nat := (if j < 172 then (if j < 12 then (if j = 6 then 0x2b7b4e9cc3473f148569ffd3a45b9545506 else 0) else (if j < 118 then (if j = 12 then 0x307c6f20a156fe33f15cffd7442fb042cc8 else 0) else (if j = 118 then 0x293a4ffcca5278649d41e496d44ff73b10b else 0))) else (if j < 225 then (if j < 224 then (if j = 172 then 0x814010efea55b6467d82513d82cfe8538fb else 0) else (if j = 224 then 0x82fffea8dded8ce501b5ebd33ee5704a0cd else 0)) else (if j < 398 then (if j = 225 then 0x1e396ea4d0497fb4ed2cffd394e78a37529 else 0) else (if j = 398 then 0x653d9e12f85f876e3801eff4250011ac8fb else 0))))
private def unbiased (j : Nat) : Nat := (if j < 263 then (if j < 159 then (if j < 96 then (if j < 60 then (if j < 30 then (if j = 4 then 0x8000193e437859c869d7996bf8694d9212f else 0) else (if j = 30 then 0x803ffb45afbd5936f53c83ebf4ca29789f5 else 0)) else (if j < 80 then (if j = 60 then 0x803ffc81c799d893f62e6def34f23e85dc5 else 0) else (if j < 83 then (if j = 80 then 0x800019165d8617291d8c95ed78b13593124 else 0) else (if j = 83 then 0x800016ee1379a7d8d19b6f2c8726048898e else 0)))) else (if j < 111 then (if j < 100 then (if j = 96 then 0x803ffa8da6a6da0659e67c2e2569f27b5f4 else 0) else (if j = 100 then 0x800019f20477de0845af9a6ac899418d152 else 0)) else (if j < 125 then (if j = 111 then 0x800018863c99d9996d4889ec5999448dd33 else 0) else (if j < 135 then (if j = 125 then 0x803ffbb971b49de3f1f573f064ddf4819fa else 0) else (if j = 135 then 0x803ff5858d87eb26a697b4b0ca00f186c97 else 0))))) else (if j < 185 then (if j < 180 then (if j < 171 then (if j = 159 then 0x803ff5fdd87f2c1881cbb8ab071d2f8b54b else 0) else (if j = 171 then 0x8000194643942345319c75ae38a59d7fd82 else 0)) else (if j < 182 then (if j = 180 then 0x800015be4a73a33975e971ad7659cf951a9 else 0) else (if j < 184 then (if j = 182 then 0x8000158e725ca0c91667716c463da291203 else 0) else (if j = 184 then 0x800016169388e095965870f158fd9563dc6 else 0)))) else (if j < 211 then (if j < 193 then (if j = 185 then 0x8000188e0b8ee53649b1816a989d7c829a6 else 0) else (if j < 197 then (if j = 193 then 0x803ffc7c89a0f1a1825ba532f61d90918df else 0) else (if j = 197 then 0x800015f2a9931d05726373f0b99973619c6 else 0))) else (if j < 248 then (if j = 211 then 0x800016ba7983e3057a3b6db138b1ad695b9 else 0) else (if j < 254 then (if j = 248 then 0x803ff529c85c6c6716f2bcefba29178086f else 0) else (if j = 254 then 0x803ffc0df29395a6c5b37d6ab5065f829b6 else 0)))))) else (if j < 354 then (if j < 308 then (if j < 280 then (if j < 265 then (if j = 263 then 0x803ffb3076c26b433a33a9703669d97f4e8 else 0) else (if j = 265 then 0x80001a1a416a5b0825d7a268d7e14e9195e else 0)) else (if j < 288 then (if j = 280 then 0x803ffb25ab79d51ae19b80f328166c4f91c else 0) else (if j < 307 then (if j = 288 then 0x800018f937955be99e108c63e901209d1bd else 0) else (if j = 307 then 0x803ff59d9a6caa15c73ca96c7aa12390c86 else 0)))) else (if j < 327 then (if j < 314 then (if j = 308 then 0x803ff669ef797099d514ae20e7c174805d5 else 0) else (if j < 321 then (if j = 314 then 0x803ff58a91656bd6f9fdc4201739588f98b else 0) else (if j = 321 then 0x803ff1db5b561fc80ad87afa0808696f24d else 0))) else (if j < 332 then (if j = 327 then 0x803ff77fc56917b6859c76bd973d6a7d91e else 0) else (if j < 352 then (if j = 332 then 0x803ff5c989bb3e531d6b55f1931f519dd02 else 0) else (if j = 352 then 0x803ffbd5bdbe1985117a70e904825f7ce3b else 0))))) else (if j < 383 then (if j < 367 then (if j < 365 then (if j = 354 then 0x803ff232967f6175138671f7d5f49091a69 else 0) else (if j = 365 then 0x803da63fe36559f6c1aa7d3ff7ad3377d0f else 0)) else (if j < 368 then (if j = 367 then 0x80001a15b373a4a771d382e43701d6905da else 0) else (if j < 374 then (if j = 368 then 0x80001a55104767c9a658975824fe19a1e42 else 0) else (if j = 374 then 0x803ffa1d1ac1cbec11973e301b7156ab129 else 0)))) else (if j < 395 then (if j < 389 then (if j = 383 then 0x80001829c86c260895f98fa8c80182841a3 else 0) else (if j < 393 then (if j = 389 then 0x800019d9ea7e64d669c085e618c214685a3 else 0) else (if j = 393 then 0x80001d7184612575b9d7a1e97714e683a28 else 0))) else (if j < 400 then (if j = 395 then 0x803ff850bccc0f7c4df54e33db5904b50dc else 0) else (if j < 407 then (if j = 400 then 0x803e147989497ffad580485dc79fe830275 else 0) else (if j = 407 then 0x800016fe4bb75c792d08a6e286e62570d9b else 0)))))))

private theorem window0 : allNat 16 (fun d => checkPair 394 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 394 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 394 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 394 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 394 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 394 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 394 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 394 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 394 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 394 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 394 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 394 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 394 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 394 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 394 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 394 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 394 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 394 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 394 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 394 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 394 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 394 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 394 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 394 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 394 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 394 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 394. -/
theorem checked : Rows 394 395 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row394

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
