import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row198

private def orth (j : Nat) : Nat := (if j < 209 then (if j < 132 then (if j < 86 then (if j < 29 then (if j < 23 then (if j = 11 then 0xcc7bf36d43fc0df5c3a35d4deffd3235fa4 else 0) else (if j = 23 then 0x9dc015b1ae2afc943b6543d0174f8c387b1 else 0)) else (if j < 85 then (if j = 29 then 0xc23843f7083317fa2f254f718345be477ff else 0) else (if j = 85 then 0xd3fa24391fffd1750b7b54546e3d0d373f2 else 0))) else (if j < 113 then (if j < 103 then (if j = 86 then 0x994045897f18fff54b6b49d13687e0247b4 else 0) else (if j = 103 then 0x76bff4addce28eece14a71c95f1d7dca936 else 0)) else (if j < 116 then (if j = 113 then 0x82ff0ffd15e08bd56953d0113dfc795fa38 else 0) else (if j < 120 then (if j = 116 then 0x7d3fffa512ed925534dcf24ecfa9054414c else 0) else (if j = 120 then 0xbac4d54d6e323ff44b6634167857702f788 else 0))))) else (if j < 161 then (if j < 152 then (if j < 135 then (if j = 132 then 0xd936354b6f0e164933573979a35d6c4ffff else 0) else (if j = 135 then 0xc7fb434d64ffca8643925748ff8d853c7bb else 0)) else (if j < 156 then (if j = 152 then 0x7a3ff41a25ee100d74c05293dee14af9493 else 0) else (if j = 156 then 0x75feaffd39ed8c159cebeace1e0ce540e0a else 0))) else (if j < 181 then (if j < 174 then (if j = 161 then 0x80fe5ffd0be3d214c117d9ce8fc8a162d93 else 0) else (if j = 174 then 0xb103237dce25bff5ff404712e8df6921b8f else 0)) else (if j < 194 then (if j = 181 then 0x76fff4667fdf0d3c6cfe68d21ff96cdfc52 else 0) else (if j < 196 then (if j = 194 then 0x75fff4ada4e452dcbd455ccfad1d7de1949 else 0) else (if j = 196 then 0xdd39d5fb4f0057393b70383ee28d096a3de else 0)))))) else (if j < 284 then (if j < 256 then (if j < 221 then (if j < 215 then (if j = 209 then 0x7f7fff68e8f29085810ced92fdfcdf3b1d1 else 0) else (if j = 215 then 0xd3baa49122ffcf157b6b484e1ef95f4abb8 else 0)) else (if j < 248 then (if j = 221 then 0x78bff40587ec516e013165880e753cddd9b else 0) else (if j = 248 then 0xbffa236968ff4b66f74d59ccdd35ba31bff else 0))) else (if j < 269 then (if j < 264 then (if j = 256 then 0x6f3ff35617eb8d7dd51b6d08bf495ce3507 else 0) else (if j = 264 then 0xcbbef33b3b3916c8e76d4ff2a489b7303ff else 0)) else (if j < 278 then (if j = 269 then 0xec7c951b9313d85737872fba155d523e7ff else 0) else (if j < 282 then (if j = 278 then 0xc138a3d965f950c62b2a5b126c7d7337bff else 0) else (if j = 282 then 0x883fbffd26e585666557d011ed147e472c4 else 0))))) else (if j < 341 then (if j < 311 then (if j < 307 then (if j = 284 then 0xad8056219f2dfe6417373917663b662cfff else 0) else (if j = 307 then 0xc73774395ffdd0057f3d4d0ded118948bff else 0)) else (if j < 335 then (if j = 311 then 0xbb82137db8373ff563363b941a1f742db21 else 0) else (if j = 335 then 0x7cfd5ffcfbec93c49cf1e34f3f20ae525c2 else 0))) else (if j < 380 then (if j < 349 then (if j = 341 then 0x7b7ff43992f0532dd4f84e8f9d852df6166 else 0) else (if j = 349 then 0x71bff485feea0c0cb94c5f0cbe1da7ded11 else 0)) else (if j < 386 then (if j = 380 then 0x93001465cf24bad65744550e1823922ff73 else 0) else (if j < 387 then (if j = 386 then 0x84bee41203ed531de89a58d42ffd00ea8b2 else 0) else (if j = 387 then 0x88ffff98b3ebd5c52514d813df5870571c1 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 355 then (if j = 341 then 0x80001a29d459aa08cd6aa31d580a7f561c6 else 0) else (if j < 377 then (if j = 355 then 0x800017d66e4264f9edca7cde485a8b82d7d else 0) else (if j = 377 then 0x8000156aaf816557d9a7851c680ebf7bd75 else 0))) else (if j < 404 then (if j < 402 then (if j = 391 then 0x8000193e564e6c6571ff98625835b96a20c else 0) else (if j = 402 then 0x800012d6579c08ac5ee37755e91a78869ed else 0)) else (if j < 406 then (if j = 404 then 0x803ff786de35d4ce8d7bc108da431520a48 else 0) else (if j = 406 then 0x803ff8261bab039ec1477132d7d9da48e1a else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 198 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 198 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 198 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 198 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 198 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 198 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 198 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 198 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 198 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 198 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 198 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 198 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 198 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 198 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 198 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 198 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 198 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 198 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 198 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 198 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 198 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 198 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 198 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 198 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 198 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 198 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 198. -/
theorem checked : Rows 198 199 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row198

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
