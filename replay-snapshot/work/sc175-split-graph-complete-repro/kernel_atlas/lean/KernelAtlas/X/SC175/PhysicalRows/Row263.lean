import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row263

private def orth (j : Nat) : Nat := (if j < 200 then (if j < 109 then (if j < 43 then (if j < 16 then (if j < 14 then (if j = 2 then 0x8b4014b136f6911d615b500c9d6557e35ba else 0) else (if j = 14 then 0xdaf5a48d1bffd294fb5c4d903ef5224f7ab else 0)) else (if j < 25 then (if j = 16 then 0x7abff49f851d56c83f6434fab4c95343bef else 0) else (if j = 25 then 0xe573aef4a3ffd544393fe614ef0c4f541b9 else 0))) else (if j < 67 then (if j < 58 then (if j = 43 then 0x76fff583392ad9a7973e403945c92a56f76 else 0) else (if j = 58 then 0xd2f2946d41ffd3458b0f52d46c754e443f4 else 0)) else (if j < 75 then (if j = 67 then 0x854013ed7ffdd05e4cf74a8d0edcfff8d6d else 0) else (if j = 75 then 0x93bff495b42ab8168f595210c88b8d31b36 else 0)))) else (if j < 160 then (if j < 124 then (if j < 117 then (if j = 109 then 0x76bff4d378139797ff8f3dbf84f0d856ba4 else 0) else (if j = 117 then 0x8dbff629661e3ca50f8b3b14f6db98287d5 else 0)) else (if j < 150 then (if j = 124 then 0x913ff72d851cf5e5d36b5f0fb4e7ca2fbc8 else 0) else (if j = 150 then 0xf6acaf20f8ffd1150cedf450cecca9395e3 else 0))) else (if j < 169 then (if j < 163 then (if j = 160 then 0x7a8014e5bef30eac9d2b540faf6d41e0d16 else 0) else (if j = 163 then 0xe3707e00ecedd9a540f3e7115ffce54b53e else 0)) else (if j < 190 then (if j = 169 then 0xdc75a4112bffd0859b635f927ee9133a3a6 else 0) else (if j = 190 then 0x7f3ff51f891c9a56777b38f907191442baa else 0))))) else (if j < 266 then (if j < 237 then (if j < 231 then (if j < 204 then (if j = 200 then 0x85ff47e94d20b954d36e49d52463b62ebff else 0) else (if j = 204 then 0xdaf3446d3effd0d59b344d4f7d658047fdc else 0)) else (if j < 235 then (if j = 231 then 0xe63153d54affcd85e77160ce8ea560377b0 else 0) else (if j = 235 then 0xc7f66558f0ffd554bb384316dd550b543d8 else 0))) else (if j < 247 then (if j < 245 then (if j = 237 then 0xa04014a0dff9145ea1284e8abe70dde91ff else 0) else (if j = 245 then 0xf9ee0ffcf6ffd0938d21ee8d6fac425bdd4 else 0)) else (if j < 250 then (if j = 247 then 0x8d7ff6ed97327404b3794f9016778945b85 else 0) else (if j = 250 then 0x7700150525fcd31d711938111d552df4db9 else 0)))) else (if j < 336 then (if j < 289 then (if j < 287 then (if j = 266 then 0x9e0013797efb4e8e553b60c7ff5115e617d else 0) else (if j = 287 then 0xf1341e7502ffd394fceafd10bf18f538964 else 0)) else (if j < 333 then (if j = 289 then 0x82fff3ab5c339778ef3a41b554b9ab36ff0 else 0) else (if j = 333 then 0xebee6ea8fbfa59b488b4ffcffea92a3d13b else 0))) else (if j < 384 then (if j < 366 then (if j = 336 then 0xf9b32f9cffffcc74a92af2109e945d4c1fd else 0) else (if j = 366 then 0xcf75759cf3ffd0952b543c538d61594f3e9 else 0)) else (if j < 401 then (if j = 384 then 0xcb790584b2ffd334d7863e93ff78f859b8c else 0) else (if j = 401 then 0xd773a3fcc7ffd355c39552578dd4f03ebe1 else 0))))))
private def unbiased (j : Nat) : Nat := (if j = 394 then 0x803ffa9703669d97f4e8b3076c26b433a33 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 263 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 263 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 263 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 263 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 263 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 263 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 263 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 263 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 263 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 263 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 263 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 263 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 263 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 263 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 263 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 263 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 263 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 263 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 263 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 263 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 263 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 263 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 263 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 263 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 263 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 263 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 263. -/
theorem checked : Rows 263 264 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row263

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
