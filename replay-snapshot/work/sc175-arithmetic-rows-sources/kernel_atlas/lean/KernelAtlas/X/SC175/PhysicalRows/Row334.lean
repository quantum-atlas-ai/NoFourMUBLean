import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row334

private def orth (j : Nat) : Nat := (if j < 196 then (if j < 132 then (if j < 85 then (if j < 29 then (if j < 23 then (if j = 11 then 0xe5f605b4d0f3140443a643975ffcdf4b373 else 0) else (if j = 23 then 0x6e801991533af213bb4f4c17d3636f563b4 else 0)) else (if j < 42 then (if j = 29 then 0xe5b093e3ff30d6466f4734b586818f313e3 else 0) else (if j = 42 then 0xf3f53507ff2d59f4934830ba47c12440f83 else 0))) else (if j < 113 then (if j < 86 then (if j = 85 then 0xf07546a09effd6834782369d9e78994dfdf else 0) else (if j = 86 then 0x688019911a1df7f51b4553585287d23e7c0 else 0)) else (if j < 116 then (if j = 113 then 0x8dbffd54ead8db052d63c5598e389e74556 else 0) else (if j < 120 then (if j = 116 then 0x82bffcb0f2d9a6651cd0e2969fe1776001d else 0) else (if j = 120 then 0x908018b91237b8b4135432dc04b37a487ad else 0))))) else (if j < 156 then (if j < 135 then (if j < 134 then (if j = 132 then 0xe9aa653fff2796b58b472d77c7296841798 else 0) else (if j = 134 then 0xebf20547d81b187687432bfc64a91054fff else 0)) else (if j < 152 then (if j = 135 then 0xe4f724ecfbf8d07477c437d19ffd384afa6 else 0) else (if j = 152 then 0x817fa55d20f04f7ffcd33ed06e750ff5d7c else 0))) else (if j < 174 then (if j < 161 then (if j = 156 then 0x7e7ffe0522e91ab508cced53fe711d4f915 else 0) else (if j = 161 then 0x89bedd24edd163251110ca566ffcee7a09c else 0)) else (if j < 181 then (if j = 174 then 0x834017a169233785bb3d4d17a5038038fae else 0) else (if j < 194 then (if j = 181 then 0x7e3ff5515ce5cd4fa8fa52cddfb522e4936 else 0) else (if j = 194 then 0x7e3ff67490d614ff754f514d8c7123d7e45 else 0)))))) else (if j < 280 then (if j < 248 then (if j < 215 then (if j < 209 then (if j = 196 then 0xf52d264bff1959848750273d27210154f77 else 0) else (if j = 209 then 0x893ffcbcbee76055152de3dabe1124544ce else 0)) else (if j < 221 then (if j = 215 then 0xfd37a64c97ffd4d307c81cd7bfecdf5b3cd else 0) else (if j = 221 then 0x81bde554b1e1526ffd515b89bd6103cee60 else 0))) else (if j < 264 then (if j < 256 then (if j = 248 then 0xdc373530fefacff54b7b3b94cda1663e7ff else 0) else (if j = 256 then 0x797e046544e94d8ffd275dc95e7920dadcb else 0)) else (if j < 269 then (if j = 264 then 0xe3f2440fff4257a50f393b7328a5a02b76a else 0) else (if j < 278 then (if j = 269 then 0xed6bb5cfff3d5a8363182d73b9b5813c731 else 0) else (if j = 278 then 0xdbf5a5e8f6f994f47b3e3f5a6cc10f47fff else 0))))) else (if j < 311 then (if j < 284 then (if j < 282 then (if j = 280 then 0xeaf72463ff2e9536b72f2d3b6541863b7d3 else 0) else (if j = 282 then 0x92fffd84ffe61315c565ced92d3c9a561f2 else 0)) else (if j < 307 then (if j = 284 then 0x7d401a91513e71a3d703469eb27729513f1 else 0) else (if j = 307 then 0xdf33e5c50af61583af6a31156d4541557ff else 0))) else (if j < 341 then (if j < 335 then (if j = 311 then 0x8d0017394544b684ef373c9a16477350f27 else 0) else (if j = 335 then 0x86bffe3cdde6a09464d7e2d49fc4d5638d9 else 0)) else (if j < 386 then (if j = 341 then 0x857ff5b8b7e6944fe50448ccdd0cf4e4e45 else 0) else (if j < 387 then (if j = 386 then 0x8cffc50943ebd1bfc0c1508ceffcdce2d8a else 0) else (if j = 387 then 0x963ffce48fde62c54940cb9aff5cb36d8e2 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 355 then (if j = 341 then 0x800018fa3c6a28e8493e7b2c0859ed83943 else 0) else (if j < 377 then (if j = 355 then 0x8000181ea42b5f8b25e75428376e08a11c6 else 0) else (if j = 377 then 0x800015a6d070e098fdbd5fe6472642965b9 else 0))) else (if j < 402 then (if j = 391 then 0x80001926493b6b95da5383685859967bdd3 else 0) else (if j < 406 then (if j = 402 then 0x8000132e5ca8ca3c1a8e6d9b784a31969f5 else 0) else (if j = 406 then 0x803ff9e1f0b8c03d9d4b732f884d355da7f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 334 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 334 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 334 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 334 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 334 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 334 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 334 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 334 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 334 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 334 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 334 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 334 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 334 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 334 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 334 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 334 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 334 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 334 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 334 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 334 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 334 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 334 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 334 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 334 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 334 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 334 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 334. -/
theorem checked : Rows 334 335 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row334

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
