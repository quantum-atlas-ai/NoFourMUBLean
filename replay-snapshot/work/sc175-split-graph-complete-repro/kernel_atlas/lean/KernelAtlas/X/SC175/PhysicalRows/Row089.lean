import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row089

private def orth (j : Nat) : Nat := (if j < 196 then (if j < 120 then (if j < 85 then (if j < 29 then (if j < 23 then (if j = 11 then 0xd9b68470f5ffd2353f7d5412df7cf04579f else 0) else (if j = 23 then 0x7b8017bd982ff3049b63501255937c443ab else 0)) else (if j < 42 then (if j = 29 then 0xd4b3241768275ab863343e34c54567417ff else 0) else (if j < 51 then (if j = 42 then 0xeafb247f7a14dbc7677f343ce58cc74ebff else 0) else (if j = 51 then 0x90bcbe6bfd22e3669801e239e7a8ca4251e else 0)))) else (if j < 103 then (if j < 86 then (if j = 85 then 0xd9f3f540e6ffd564cf424c996db0d04c3cc else 0) else (if j = 86 then 0x768017996616b875c7615452f4bbe52d3b9 else 0)) else (if j < 113 then (if j = 103 then 0x807ff4891cf1108e755962877ea932d15de else 0) else (if j < 116 then (if j = 113 then 0x8fbffedce3f0d2f4c544d9950f1c4561db7 else 0) else (if j = 116 then 0x88ff5e14ebf0dbb4d0def491dffd15494d8 else 0))))) else (if j < 156 then (if j < 134 then (if j < 132 then (if j = 120 then 0x9d8016f15d2bba1493743957069789347ae else 0) else (if j = 132 then 0xe9afc52fc40659a75b672b3b958d15493ff else 0)) else (if j < 135 then (if j = 134 then 0xd6f4553337155b39033538fb03c0e466bff else 0) else (if j < 152 then (if j = 135 then 0xd4f5f43922ffcf558b7a4e4e7f1948487b0 else 0) else (if j = 152 then 0x817fc4256bfd50de7cea42d05e7109ffd4c else 0)))) else (if j < 174 then (if j < 161 then (if j = 156 then 0x82ffff110dfb1324e4d7f6d0dee4c93f598 else 0) else (if j = 161 then 0x8c7d0e34f9e35ab4a519da923ffca66812e else 0)) else (if j < 181 then (if j = 174 then 0x8fc015a5bd19b8867b4d5292d6f78726bab else 0) else (if j < 194 then (if j = 181 then 0x7ebff429b1f28ebdf113570e0f8d22ec50f else 0) else (if j = 194 then 0x7e7ff510daed554df15c4ecdacad31e3601 else 0)))))) else (if j < 307 then (if j < 256 then (if j < 215 then (if j < 209 then (if j = 196 then 0xe9b1a6438f005b871b622e3ef56cb064bbd else 0) else (if j = 209 then 0x8c7ffe14b6fd9834e912f3967e9cd43e956 else 0)) else (if j < 221 then (if j = 215 then 0xdef4f574e4ffd3f4bf533f53be991658baa else 0) else (if j < 248 then (if j = 221 then 0x823ff410ddf7529f115659c6fe08f8dea36 else 0) else (if j = 248 then 0xcc75845129ffcfa6373d4f521d057b3dfef else 0)))) else (if j < 269 then (if j < 264 then (if j = 256 then 0x78fff31976fbce5efd315e46cee118e91a6 else 0) else (if j = 264 then 0xe0f8a37fa6291af6ff683b3566a95e2e3ff else 0)) else (if j < 278 then (if j = 269 then 0xfef4a533fb09dcf513801efb07b5023a3ff else 0) else (if j < 282 then (if j = 278 then 0xcd34a4b520ffd3f58f125056fc6d2d44ff5 else 0) else (if j = 282 then 0x957ffee0f0f88c05994fdb964e304446246 else 0))))) else (if j < 355 then (if j < 335 then (if j < 311 then (if j = 307 then 0xd33384e528ffd3a4ab3d43524d0d4d51ff8 else 0) else (if j = 311 then 0x9880158d9f36f725cf3e4894b813753b32e else 0)) else (if j < 341 then (if j = 335 then 0x8a3f0f2cd8f699b424dfee514ffc885395e else 0) else (if j < 349 then (if j = 341 then 0x83bff47cebf8548e992845ccdd08fff2e10 else 0) else (if j = 349 then 0x7bfff4915bf68dede94f500a5da96ce35b9 else 0)))) else (if j < 386 then (if j < 377 then (if j = 355 then 0x833ffe2d25f310353d33ec14ccf4cd425f1 else 0) else (if j = 377 then 0x8c3ffee913f29264dd0be0d05f507455dd9 else 0)) else (if j < 387 then (if j = 386 then 0x8b7ff3f962fa526ed8da4ecdafa8dcf1561 else 0) else (if j < 397 then (if j = 387 then 0x967ffe6091f4dbb4cd17df568ff0685a94d else 0) else (if j = 397 then 0xd1fad484fdffd0f547835a8eae856633bd7 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 355 then (if j = 341 then 0x8000198a1d612998754793a568f1ee6b584 else 0) else (if j < 387 then (if j = 355 then 0x800018328236e0aa91e96a63a83608921c0 else 0) else (if j = 387 then 0x80001491da796a9806727720881242841c8 else 0))) else (if j < 402 then (if j = 391 then 0x800019925c45eac4fe4090a5f9255d69614 else 0) else (if j < 406 then (if j = 402 then 0x800012ca55a788fc3abe6fd7f8fa418fa06 else 0) else (if j = 406 then 0x803ff95df9a6c24e555b6f33f8b5455b626 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 89 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 89 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 89 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 89 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 89 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 89 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 89 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 89 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 89 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 89 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 89 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 89 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 89 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 89 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 89 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 89 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 89 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 89 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 89 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 89 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 89 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 89 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 89 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 89 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 89 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 89 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 89. -/
theorem checked : Rows 89 90 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row089

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
