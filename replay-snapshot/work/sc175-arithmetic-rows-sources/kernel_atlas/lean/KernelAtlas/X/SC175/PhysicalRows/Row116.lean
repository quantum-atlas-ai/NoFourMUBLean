import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row116

private def orth (j : Nat) : Nat := (if j < 198 then (if j < 81 then (if j < 52 then (if j < 28 then (if j < 8 then (if j = 3 then 0x9f4091d1936bb4b40bff609453c3ea32396 else 0) else (if j = 8 then 0x813ffe3d24f797b550a0cd933d7a1c5c0ac else 0)) else (if j < 50 then (if j = 28 then 0x878012119e6c31257fbd5ad2b55b8b323c1 else 0) else (if j = 50 then 0x743fff416b4b943e54bfe34875257be758a else 0))) else (if j < 73 then (if j < 61 then (if j = 52 then 0xa20461f99657730587ff70d634777d2cb8e else 0) else (if j = 61 then 0xc2396ffd6346b2b64cc7cc8d94fbf83f5c2 else 0)) else (if j < 74 then (if j = 73 then 0x6d3ffeedf144917e489af48dd5a8b3ed97e else 0) else (if j = 74 then 0xe537f14bb557f497b564423972bbff4a98b else 0)))) else (if j < 133 then (if j < 106 then (if j < 89 then (if j = 81 then 0xe07f42d3dc3775c8b50a3cf8938bff2d9ed else 0) else (if j = 89 then 0x777f5f491dffd15494d8e14ebf0dbb4d0de else 0)) else (if j < 108 then (if j = 106 then 0x81bfff3905f61565849fcad39e9e1a3f4de else 0) else (if j = 108 then 0xd1793f59504ef8d518ccffd265db5b3bd1a else 0))) else (if j < 143 then (if j < 137 then (if j = 133 then 0xdebd01bb8737f8898d4126fdc437ff4f142 else 0) else (if j = 137 then 0xebbd41b7b758f5a7694448fff2fb934b161 else 0)) else (if j < 146 then (if j = 143 then 0xc63a6ffd7141f3e5a8e2dad0c5bbe037160 else 0) else (if j < 153 then (if j = 146 then 0xcdf6effd3f58b134f110c952442ff54e97d else 0) else (if j = 153 then 0x8e3fcf70beffd5a42105e953bd5dff5c05b else 0)))))) else (if j < 262 then (if j < 241 then (if j < 219 then (if j < 207 then (if j = 198 then 0x833fff24ecfa9054414cfa512ed925534dc else 0) else (if j = 207 then 0xac401341b954f2b413f57f55d36f6f3e763 else 0)) else (if j < 232 then (if j = 219 then 0xe076fffd065cf854a4daf1d393f7b448d2b else 0) else (if j = 232 then 0x6b7ffee9ac48562e2c8ceec646752ed7db6 else 0))) else (if j < 246 then (if j < 244 then (if j = 241 then 0xd0ba1ffd5748379514ccf10da4dbc544157 else 0) else (if j = 244 then 0x74be8e2dbc47d0fe84eaffcc36ace3db942 else 0)) else (if j < 255 then (if j = 246 then 0xd9361ffd095eb4652cedd257846ffa3b13f else 0) else (if j = 255 then 0xbe336f394f536ed61d21b115a517ff44d8b else 0)))) else (if j < 347 then (if j < 293 then (if j < 283 then (if j = 262 then 0x81bffee597500c6e9106fd5224ccd0eed2c else 0) else (if j = 283 then 0x53863005e6a894acc6fb7dcdd461a8bff6c else 0)) else (if j < 334 then (if j = 293 then 0x7a3ffecd2d49930f1106edc805d59de212f else 0) else (if j = 334 then 0x7dbffe2969fe1776001dcb0f2d9a6651cd0 else 0))) else (if j < 360 then (if j < 356 then (if j = 347 then 0x81feae7130ffd834ec77d48fcd06646048c else 0) else (if j = 356 then 0xb2844305db3eb0f577ff8f5693f36131b36 else 0)) else (if j < 363 then (if j = 360 then 0x88bffebcbfedd514d954e2973dc187580ad else 0) else (if j < 378 then (if j = 363 then 0xe6f630079a633727b57a3bbec2ebea5dd0b else 0) else (if j = 378 then 0x823efed121ffd18470f8f50ebdbdb55c8ab else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j = 393 then 0x803ffb41398db654c52a91512695ec7db22 else 0) else (if j = 402 then 0x800016724167d1fc52508e9716161b94265 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 116 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 116 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 116 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 116 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 116 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 116 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 116 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 116 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 116 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 116 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 116 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 116 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 116 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 116 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 116 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 116 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 116 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 116 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 116 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 116 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 116 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 116 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 116 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 116 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 116 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 116 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 116. -/
theorem checked : Rows 116 117 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row116

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
