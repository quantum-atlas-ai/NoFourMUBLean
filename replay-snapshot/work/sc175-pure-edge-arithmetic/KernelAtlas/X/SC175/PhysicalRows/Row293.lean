import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row293

private def orth (j : Nat) : Nat := (if j < 174 then (if j < 96 then (if j < 30 then (if j < 23 then (if j < 18 then (if j = 9 then 0x4a036d70ae912230078ece17f3e0c3787ad else 0) else (if j = 18 then 0xd57f552bf642162f687d207cf58903ffd4c else 0)) else (if j < 24 then (if j = 23 then 0xfbbb260bff3c3ea2f0e825bec327f05fd47 else 0) else (if j = 24 then 0xd53eb507e33f15dfc891353ff44cbcf817d else 0))) else (if j < 79 then (if j < 60 then (if j = 30 then 0xadc202fb6c60978377ff43ff926d6564b67 else 0) else (if j = 60 then 0xa785b4cb5c5196432bff383853816b73384 else 0)) else (if j < 86 then (if j = 79 then 0x803ff62540fb550db08f5be62cc8d1d0ce9 else 0) else (if j = 86 then 0xe43907439d51f87348f34a76f3f7ff4495a else 0)))) else (if j < 125 then (if j < 116 then (if j < 113 then (if j = 96 then 0x88c0142b5f681822bbc73f3d148910547b0 else 0) else (if j = 113 then 0x723ffe610f5b5dad64b9cbd2c71c9df955c else 0)) else (if j < 120 then (if j = 116 then 0x863ffedc805d59de212fecd2d49930f1106 else 0) else (if j = 120 then 0xdf7ff6bfd234f9c4c8dd2c36751fc959174 else 0))) else (if j < 156 then (if j < 139 then (if j = 125 then 0xa442244b6c43d893abff43f553313183793 else 0) else (if j = 139 then 0x82bff57125e60fbe056b54989dc938dc90a else 0)) else (if j < 159 then (if j = 156 then 0x79fffe409f58a25e30bdee0ab4a93cfad4b else 0) else (if j < 161 then (if j = 159 then 0xd4b8f45fcf5a15bdb8e94073955d52ffd1d else 0) else (if j = 161 then 0x7abffddd146498dd310ad21715f8e9e1959 else 0)))))) else (if j < 282 then (if j < 218 then (if j < 205 then (if j < 189 then (if j = 174 then 0xdbfff87baf39f5837d15477f94a3a32b971 else 0) else (if j = 189 then 0x7c3ff47107fe0faea1435cdc6e28ebe24c9 else 0)) else (if j < 209 then (if j = 205 then 0xdf39b2fbe44f153f35024cfb03fd14ffd0b else 0) else (if j = 209 then 0x7e7fff587f539dbe80e0eb92452cd7fe115 else 0))) else (if j < 254 then (if j < 253 then (if j = 218 then 0xd677b3ff7457d4af550f4a3ff3cd44d1d5b else 0) else (if j = 253 then 0x763ff58ce9fe94ee90c84adf9e98bfda10f else 0)) else (if j < 272 then (if j = 254 then 0x9cc5240b4b6d1732b7e03dfff3b15b57368 else 0) else (if j = 272 then 0xc6b7d56b544cd6af04f43dfff4c126c619c else 0)))) else (if j < 335 then (if j < 311 then (if j < 308 then (if j = 282 then 0x787d0d6cf862632d589bca0ed64ce7ffd71 else 0) else (if j = 308 then 0xc5f77553cc4e57ad7cce4932157107ffd59 else 0)) else (if j < 314 then (if j = 311 then 0xe4bfb843d228fd43f4aa223ff467b63bdbb else 0) else (if j = 314 then 0xe17a63ffe74d11afb8de307ff46142f710a else 0))) else (if j < 355 then (if j < 352 then (if j = 335 then 0x793ffdacf75bdd4e5cc3e613d49905e117c else 0) else (if j = 352 then 0xbcc7a4574445d7a463ff40f822619e86f2a else 0)) else (if j < 361 then (if j = 355 then 0x76bd0ee4a04c217dc0f0e04ae6352cffd19 else 0) else (if j < 380 then (if j = 361 then 0x868194a77a6755d18fff32fef4c9184cfc9 else 0) else (if j = 380 then 0xe1f6179f8b4eb9a2811a48fff39ba83896f else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 314 then (if j = 24 then 0x800018c1db8564f651fe9019a85dbf6f294 else 0) else (if j < 377 then (if j = 314 then 0x80001925fa799966aa9891da28619a6deae else 0) else (if j = 377 then 0x8000162ad7969b8671f16b26f8a1d35d676 else 0))) else (if j < 396 then (if j = 386 then 0x803ff61c29acaed85e986865a5dab417f7c else 0) else (if j < 401 then (if j = 396 then 0x800019de3688dc16e9b58ca006b6126c65e else 0) else (if j = 401 then 0x803ede2001a1a256be1df82614e1433f248 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 293 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 293 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 293 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 293 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 293 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 293 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 293 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 293 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 293 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 293 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 293 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 293 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 293 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 293 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 293 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 293 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 293 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 293 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 293 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 293 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 293 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 293 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 293 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 293 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 293 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 293 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 293. -/
theorem checked : Rows 293 294 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row293

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
