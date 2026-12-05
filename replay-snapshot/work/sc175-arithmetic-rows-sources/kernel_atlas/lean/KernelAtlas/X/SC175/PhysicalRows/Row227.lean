import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row227

private def orth (j : Nat) : Nat := (if j < 189 then (if j < 126 then (if j < 60 then (if j < 33 then (if j < 30 then (if j = 29 then 0x97c014df7d3cb725ed6e6d3515bb5a31d6d else 0) else (if j = 30 then 0xe770f5417d3035547fff9a18e2f72f4071e else 0)) else (if j < 42 then (if j = 33 then 0xd9be9f04e149ffb4412dffd6146faa41cd4 else 0) else (if j = 42 then 0x95810313b23c36a7954b47f61453ff36195 else 0))) else (if j < 96 then (if j < 79 then (if j = 60 then 0xf1f853512e5879d403ff5353b40b9d387f9 else 0) else (if j = 79 then 0x7dbffd7cf0f74f261d5cf1921d797f584dc else 0)) else (if j < 125 then (if j = 96 then 0xed2c73ed693af5f54fff7c5753f77430b67 else 0) else (if j = 125 then 0xe9718395275f7823d7ff5cd7d367b93ab94 else 0)))) else (if j < 134 then (if j < 131 then (if j < 130 then (if j = 126 then 0xfb78ef4d1f2dfff6a0affbc9f483df321ab else 0) else (if j = 130 then 0xdc796fa1213bfb24a12fe5cf740bff4ad46 else 0)) else (if j < 132 then (if j = 131 then 0x7cfdcdc8dbffcd057586fb113d85705bcc0 else 0) else (if j = 132 then 0x710014075936b7b7f953417925b7834c14b else 0))) else (if j < 152 then (if j < 139 then (if j = 134 then 0x7fc01203a954b70691714cfa33bbc350139 else 0) else (if j = 139 then 0x807cbd8921ffd125f4f0d2d07d32355b0c1 else 0)) else (if j < 181 then (if j = 152 then 0x71bffe65c74aca2e6939e0d3b4fd06f8d1a else 0) else (if j < 183 then (if j = 181 then 0x77bffda1595690be0d57cfd0959daee0921 else 0) else (if j = 183 then 0xddf5bf15443835b67d1cc61014d7ff419ae else 0)))))) else (if j < 256 then (if j < 221 then (if j < 196 then (if j < 194 then (if j = 189 then 0x77fffdf0f6fe1135fd03ccd32e260e4f8c6 else 0) else (if j = 194 then 0x7cfffd75f644ce3e9d0ff54ef734e5da91f else 0)) else (if j < 217 then (if j = 196 then 0x69c071bba344f708914724fbc437ff55d4d else 0) else (if j = 217 then 0xef360fa93e27fd85b8f3f20e251bff3154b else 0))) else (if j < 253 then (if j < 240 then (if j = 221 then 0x87fffd461852944cd8d4ded0d6c0f6ce199 else 0) else (if j = 240 then 0xdbb8fe5d1244bdb5411bffcef45f6650952 else 0)) else (if j < 254 then (if j = 253 then 0x7e3ffe40f5fa4bc5c964eb918ef15f42915 else 0) else (if j = 254 then 0xf5729499a51ef62567ff9b9283d3153bb73 else 0)))) else (if j < 296 then (if j < 269 then (if j < 264 then (if j = 256 then 0x7ebffda5a34fd52d7506c60e361d8fda985 else 0) else (if j = 264 then 0xa90014dfa328f826e1495d32d5b3be1f5b8 else 0)) else (if j < 280 then (if j = 269 then 0x7d401453492935691d622e33a5c3eb439a6 else 0) else (if j = 280 then 0x9f4013dfc845764681275b78840b98319ac else 0))) else (if j < 328 then (if j < 313 then (if j = 296 then 0xd7f77f450849b8655925d6d6a43fff41d25 else 0) else (if j = 313 then 0xe2745e156b30fd65d102ffcca5d35442965 else 0)) else (if j < 361 then (if j = 328 then 0xd2f4cd8935473c853538ffd375c32248118 else 0) else (if j < 396 then (if j = 361 then 0xf8f022e5623df9057bff6d91449b732f7df else 0) else (if j = 396 then 0x87bdbe211cffcaa5b547f10ede01a34dcf4 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 361 then (if j = 341 then 0x800017919a85eb78d181615f793e5560260 else 0) else (if j < 386 then (if j = 361 then 0x800017b26d641979123c7ae22991ad82dd7 else 0) else (if j = 386 then 0x8000150594b066d7b61165dff98e395be5e else 0))) else (if j < 393 then (if j = 392 then 0x803fc8e89afcd2858aaf385f3ffe44439dc else 0) else (if j < 406 then (if j = 393 then 0x803f87df6d3fb124d15891bff868c45c16c else 0) else (if j = 406 then 0x803ba979dcad401cbde170ecb77ea953d9b else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 227 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 227 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 227 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 227 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 227 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 227 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 227 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 227 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 227 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 227 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 227 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 227 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 227 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 227 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 227 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 227 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 227 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 227 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 227 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 227 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 227 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 227 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 227 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 227 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 227 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 227 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 227. -/
theorem checked : Rows 227 228 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row227

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
