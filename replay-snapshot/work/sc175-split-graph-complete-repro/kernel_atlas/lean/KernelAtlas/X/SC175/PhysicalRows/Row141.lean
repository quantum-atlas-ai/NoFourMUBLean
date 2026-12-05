import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row141

private def orth (j : Nat) : Nat := (if j < 204 then (if j < 78 then (if j < 56 then (if j < 27 then (if j < 14 then (if j = 2 then 0x19b8c4a7e418bff650fe37fdc5c7fd2653e else 0) else (if j = 14 then 0x8dbffce939fa86969995f54d6e355752528 else 0)) else (if j < 35 then (if j = 27 then 0x6c7ff0cb1ff81049e5513378ecd61f47d33 else 0) else (if j = 35 then 0x6e4015d53a31fb6463bb76d3b3473353799 else 0))) else (if j < 67 then (if j < 59 then (if j = 56 then 0x70ba610f73ffcff8a12338b81e1dd23915f else 0) else (if j = 59 then 0x3f751b515947bf25ad58ffd295cac25155f else 0)) else (if j < 75 then (if j = 67 then 0x17b345cfff2c3de508bf67b9e56bb104da6 else 0) else (if j = 75 then 0x407b2cc5692c3ff6352aed4ef56f7b3c595 else 0)))) else (if j < 144 then (if j < 124 then (if j < 117 then (if j = 78 then 0x7cfffd017a624c2eed3fd8cf960dcfd88f0 else 0) else (if j = 117 then 0x2f773ccd29427ff4b170f515f573634090c else 0)) else (if j < 136 then (if j = 124 then 0x28ba0d39123efff5614ee291f37bd44b577 else 0) else (if j = 136 then 0x767ffd09b26788ae195ee5d534f550e2500 else 0))) else (if j < 160 then (if j < 149 then (if j = 144 then 0x8a7ffcca195d8dfe38d3f18f86e11dcd13a else 0) else (if j = 149 then 0x6cc015991e587b134b9950979307ac5bb6b else 0)) else (if j < 200 then (if j = 160 then 0xdf864ffff2dffc3a5265d3c655fdc1a52b else 0) else (if j = 200 then 0x21349cfcea51bff4597dee1723db8950915 else 0))))) else (if j < 250 then (if j < 231 then (if j < 210 then (if j < 208 then (if j = 204 then 0x86feec6538ffcc37351fddce1c8615630e6 else 0) else (if j = 208 then 0x807ffd2df156058f214cfd54a5ecbfe9ce0 else 0)) else (if j < 230 then (if j = 210 then 0x6b409460c3523d741fff52d6c31bb13cbe0 else 0) else (if j = 230 then 0x49832618a3483d139bff709b41678648f87 else 0))) else (if j < 237 then (if j < 235 then (if j = 231 then 0x907ffc8d68f54ab74124ce0f2dda014c52e else 0) else (if j = 235 then 0x803fcc80c7eacba64a22ffd1bd450b640f9 else 0)) else (if j < 247 then (if j = 237 then 0x20f0c4d3cf34b9962d074f7634ffff21d9b else 0) else (if j = 247 then 0x36f98d195830fff4e966ef8e04477e57576 else 0)))) else (if j < 344 then (if j < 266 then (if j < 258 then (if j = 250 then 0x273b4567f415fdd694da3e392617ff111ad else 0) else (if j = 258 then 0x32332b492a54ff152d75ffd564d6ce5cd36 else 0)) else (if j < 290 then (if j = 266 then 0xc709473ff353e2499095ffcd4a7cf1fd3d else 0) else (if j = 290 then 0x490306ad241ab9a4b7ff979861d31b48f6a else 0))) else (if j < 384 then (if j < 348 then (if j = 344 then 0x55c255610f2c3bb4bfff851572976b3bb97 else 0) else (if j = 348 then 0x29fabee5242cfff4d93bf651248fea36d2d else 0)) else (if j < 388 then (if j = 384 then 0x82bcecf103ee07165a03ffd0eded054f137 else 0) else (if j = 388 then 0x18b16357e13c3b365d11383c144fff4014c else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j < 344 then (if j = 258 then 0x80001919c7af0f17f2493de539b23171e52 else 0) else (if j = 344 then 0x8000144e5c821d2b31ea47643a7a40739f3 else 0)) else (if j < 379 then (if j = 365 then 0x803ffad99743e77536df43dbb6b6f26f2db else 0) else (if j < 407 then (if j = 379 then 0x8036a72a490072eced833fdcf9eb3239e9f else 0) else (if j = 407 then 0x803a17127996967ffc023f9c44ae19fd206 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 141 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 141 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 141 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 141 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 141 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 141 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 141 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 141 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 141 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 141 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 141 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 141 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 141 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 141 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 141 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 141 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 141 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 141 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 141 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 141 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 141 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 141 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 141 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 141 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 141 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 141 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 141. -/
theorem checked : Rows 141 142 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row141

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
