import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row307

private def orth (j : Nat) : Nat := (if j < 153 then (if j < 87 then (if j < 37 then (if j < 15 then (if j < 10 then (if j = 8 then 0x1df622e12ae894f4bfff4f937ed922333e8 else 0) else (if j = 10 then 0x803ff357c82b11a717d8443fb4a11134bea else 0)) else (if j < 34 then (if j = 15 then 0x1ab15ed100dc1b06e073dd0eaffce1481a2 else 0) else (if j = 34 then 0x75bff453ae439713e3c84f79682cf62838d else 0))) else (if j < 74 then (if j < 61 then (if j = 37 then 0x82fff42f9a38137627ba45fcf56d25397b4 else 0) else (if j = 61 then 0x7afff3f5344a3675fbc34a11379fc23db25 else 0)) else (if j < 81 then (if j = 74 then 0x6400166d5add962e14ae5091cec8bdda5cb else 0) else (if j = 81 then 0x7e80164d5fe358dddc7d3a557dc8cdf2db5 else 0)))) else (if j < 121 then (if j < 106 then (if j < 89 then (if j = 87 then 0x26f7bdfcf7d061c67091e8cf0ffd1d5110d else 0) else (if j = 89 then 0x2d33843524d0d4d51ff84e528ffd3a4ab3d else 0)) else (if j < 108 then (if j = 106 then 0x2af354011fd11315b3ff5cd3ffdd3f33f49 else 0) else (if j = 108 then 0x857ff484d956fbd46fd31b9908b76b3e770 else 0))) else (if j < 138 then (if j < 137 then (if j = 121 then 0x7dfff3a7c53bd17687ab41faa565811e3fe else 0) else (if j = 137 then 0x790015d9dbde514d30d753121ecd0fdd55b else 0)) else (if j < 143 then (if j = 138 then 0x17780e950adc1867747ee00e4ffcf43f9ab else 0) else (if j < 146 then (if j = 143 then 0x77bff3fd1c48fa3543cf3353684fa83576d else 0) else (if j = 146 then 0x7bbff67d1d40f504bbc34b12e4c3c2417af else 0)))))) else (if j < 300 then (if j < 241 then (if j < 198 then (if j < 173 then (if j = 153 then 0x2cb8a480dce5140507ee33560e69443dbff else 0) else (if j = 173 then 0x19362e24ebe8a0769c3cffd04fd56120d23 else 0)) else (if j < 219 then (if j = 198 then 0x393774d0ded118948bff4395ffdd0057f3d else 0) else (if j = 219 then 0x897ff6d0e54cb7a43bad3398e54399463a2 else 0))) else (if j < 255 then (if j < 246 then (if j = 241 then 0x843ff4dd0e53b8246fd02f54a7cb964bb43 else 0) else (if j = 246 then 0x803ff600da38fac55fbf3e5704ebdb2bfd3 else 0)) else (if j < 285 then (if j = 255 then 0x7b7eb528f93e38e57bda4c11063bff37358 else 0) else (if j = 285 then 0x727f92bf7f3b54379fba50faf46d2b327ff else 0)))) else (if j < 346 then (if j < 334 then (if j < 320 then (if j = 300 then 0x74fff33fe94092250fe14a7987f94d05bde else 0) else (if j = 320 then 0x72ba94276f3a96076b64483644bd673a3ff else 0)) else (if j < 343 then (if j = 334 then 0x2133e31156d4541557ff5c50af61583af6a else 0) else (if j = 343 then 0xb330f3539e5d9c6f809fb8b8ffd392a579 else 0))) else (if j < 360 then (if j < 347 then (if j = 346 then 0x23706e2141d4a006a83ceace0ffd693f50f else 0) else (if j = 347 then 0x1e36433134e39384efff42913eb15f3cfe5 else 0)) else (if j < 378 then (if j = 360 then 0x2e78b438dbe3d5e4afff42175f20f9403c2 else 0) else (if j < 399 then (if j = 378 then 0x2c7924ad09db957423ff36920fc9365877c else 0) else (if j = 399 then 0x7cbff41bd62dd355c3c9397ba649272c3f8 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 362 then (if j < 346 then (if j = 327 then 0x803f7b5eba952d2520014e740156fa64aa7 else 0) else (if j = 346 then 0x80001861d78d55c71eb86f281589ef726aa else 0)) else (if j < 378 then (if j = 362 then 0x800014ee804c6d9856266be575da6d7224e else 0) else (if j = 378 then 0x80001a9a7872a066c5609e2636160a63e05 else 0))) else (if j < 394 then (if j < 392 then (if j = 391 then 0x800016e9b060aea71a626318f8965c8ba37 else 0) else (if j = 392 then 0x803ffba12b5ca43991d267b15751715b69b else 0)) else (if j < 402 then (if j = 394 then 0x803ffa96c7aa12390c8659d9a6caa15c73c else 0) else (if j < 406 then (if j = 402 then 0x800015ced4aa81587eda96e719b94047e67 else 0) else (if j = 406 then 0x803f2f917e820b0a9541ffe143fde42b65d else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 307 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 307 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 307 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 307 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 307 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 307 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 307 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 307 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 307 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 307 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 307 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 307 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 307 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 307 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 307 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 307 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 307 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 307 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 307 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 307 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 307 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 307 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 307 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 307 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 307 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 307 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 307. -/
theorem checked : Rows 307 308 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row307

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
