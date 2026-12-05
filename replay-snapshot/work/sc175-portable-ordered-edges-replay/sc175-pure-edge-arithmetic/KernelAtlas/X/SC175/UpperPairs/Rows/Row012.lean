import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row012
private def orth (j : Nat) : Nat := (if j < 229 then (if j < 128 then (if j < 77 then (if j < 43 then (if j < 35 then (if j = 16 then 0x827ff3d71d577647555956b784cf5050569 else 0) else (if j = 35 then 0xbec43ec542ffd4351c83d749dd8a90574b6 else 0)) else (if j < 67 then (if j = 43 then 0x7ffff2e76d5076d8052b4376d3dfd0445af else 0) else (if j = 67 then 0xe7774fd9e846cbde40baf30e141d13ffd39 else 0))) else (if j < 97 then (if j < 84 then (if j = 77 then 0xd5f7cf053c53bc0480d4ffd0a50b8048d13 else 0) else (if j = 84 then 0x86bfd31d9373363343a6561383c3ff41b7c else 0)) else (if j < 109 then (if j = 97 then 0xbfb9cfdd7e4775a5b4a8d34e35b3ff33997 else 0) else (if j = 109 then 0x867ff1af7554ba07f5313efda3dfb24fd43 else 0)))) else (if j < 160 then (if j < 149 then (if j < 147 then (if j = 128 then 0x7c3ff1b5975cf8c49fd75b0cf4dff333fcd else 0) else (if j = 147 then 0x79fff315d634767573d0934dc45f473e381 else 0)) else (if j < 155 then (if j = 149 then 0xa300bf113bffcd64bcfcfe884e71bf528dc else 0) else (if j = 155 then 0xd4389ffd7a41b88484d9e80e65aff838934 else 0))) else (if j < 190 then (if j < 177 then (if j = 160 then 0xf0345f4d74514c4ec101ffc985018ce98f7 else 0) else (if j = 177 then 0xd7f72ffd504e397418ddeccc8447ec4e550 else 0)) else (if j < 191 then (if j = 190 then 0x827ff3c7083e77d8c96041b51563b14c56f else 0) else (if j < 210 then (if j = 191 then 0xc4b89ebda5467b154891ffcc869b5a3d145 else 0) else (if j = 210 then 0xa7c01f68cbf5d3b45933e0508e35ed554a8 else 0)))))) else (if j < 301 then (if j < 251 then (if j < 237 then (if j < 230 then (if j = 229 then 0x85bef319825778d343ff7f55523bc63fb5d else 0) else (if j = 230 then 0x89001f4510ec4f450d37e50e5f25b73f50b else 0)) else (if j < 250 then (if j = 237 then 0xd2ba0ede3a4d0fdd2097ffcfb56cb7e695b else 0) else (if j = 250 then 0xe0727e9e0d4bc80e6d02ffd22500e2ee903 else 0))) else (if j < 279 then (if j < 266 then (if j = 251 then 0x817c62516b66f74437e45d5523a7ff37775 else 0) else (if j = 266 then 0xe63bdffd9d43d00ea4acf806a55557f1d42 else 0)) else (if j < 290 then (if j = 279 then 0xdbb56ffd4a523633a922d992247ff84e927 else 0) else (if j = 290 then 0xa2c01ee959f651960879d34bbe4e763dcf6 else 0)))) else (if j < 339 then (if j < 325 then (if j < 302 then (if j = 301 then 0x7a7cd0061e8a0efd9b647f0e342971c3b97 else 0) else (if j = 302 then 0x863ff385c63d77e3dfee98d122c3744634f else 0)) else (if j < 337 then (if j = 325 then 0x8afff3076e5ab826315a66f8338b884396a else 0) else (if j = 337 then 0xc5b51f7d4d5473456cf3c293a4cbff42981 else 0))) else (if j < 388 then (if j < 358 then (if j = 339 then 0x7d7ff33593633823cb9f6850743b9247f9a else 0) else (if j = 358 then 0xc43e4ffda837ba156081f48cb717c823d47 else 0)) else (if j < 390 then (if j = 388 then 0xd0bacf15f548921dfc85ffc8667918d9960 else 0) else (if j < 394 then (if j = 390 then 0x8f401f2565f98ca48900e548ffb5b649514 else 0) else (if j = 394 then 0xcffc6ffd7442fb042cc8f20a156fe33f15c else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 339 then (if j = 327 then 0x803ff98a438226738a0ba9d70bc1d45d1b1 else 0) else (if j < 401 then (if j = 339 then 0x80001ab6548c13e6dddb991c5919848e5d4 else 0) else (if j = 401 then 0x803ff25cd7d456294f8aa3c91b1e4c406cc else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 12 orth unbiased (12 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 12 (fun d => checkPair 12 orth unbiased (12 + (384 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 12 pass both released edge tests. -/
theorem checked : Rows 12 13 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row012

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
