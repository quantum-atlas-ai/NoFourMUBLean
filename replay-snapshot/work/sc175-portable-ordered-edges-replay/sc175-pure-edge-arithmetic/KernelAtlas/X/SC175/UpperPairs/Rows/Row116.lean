import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row116
private def orth (j : Nat) : Nat := (if j < 246 then (if j < 198 then (if j < 143 then (if j < 137 then (if j = 133 then 0xdebd01bb8737f8898d4126fdc437ff4f142 else 0) else (if j = 137 then 0xebbd41b7b758f5a7694448fff2fb934b161 else 0)) else (if j < 146 then (if j = 143 then 0xc63a6ffd7141f3e5a8e2dad0c5bbe037160 else 0) else (if j < 153 then (if j = 146 then 0xcdf6effd3f58b134f110c952442ff54e97d else 0) else (if j = 153 then 0x8e3fcf70beffd5a42105e953bd5dff5c05b else 0)))) else (if j < 232 then (if j < 207 then (if j = 198 then 0x833fff24ecfa9054414cfa512ed925534dc else 0) else (if j < 219 then (if j = 207 then 0xac401341b954f2b413f57f55d36f6f3e763 else 0) else (if j = 219 then 0xe076fffd065cf854a4daf1d393f7b448d2b else 0))) else (if j < 241 then (if j = 232 then 0x6b7ffee9ac48562e2c8ceec646752ed7db6 else 0) else (if j < 244 then (if j = 241 then 0xd0ba1ffd5748379514ccf10da4dbc544157 else 0) else (if j = 244 then 0x74be8e2dbc47d0fe84eaffcc36ace3db942 else 0))))) else (if j < 334 then (if j < 262 then (if j < 255 then (if j = 246 then 0xd9361ffd095eb4652cedd257846ffa3b13f else 0) else (if j = 255 then 0xbe336f394f536ed61d21b115a517ff44d8b else 0)) else (if j < 283 then (if j = 262 then 0x81bffee597500c6e9106fd5224ccd0eed2c else 0) else (if j < 293 then (if j = 283 then 0x53863005e6a894acc6fb7dcdd461a8bff6c else 0) else (if j = 293 then 0x7a3ffecd2d49930f1106edc805d59de212f else 0)))) else (if j < 360 then (if j < 347 then (if j = 334 then 0x7dbffe2969fe1776001dcb0f2d9a6651cd0 else 0) else (if j < 356 then (if j = 347 then 0x81feae7130ffd834ec77d48fcd06646048c else 0) else (if j = 356 then 0xb2844305db3eb0f577ff8f5693f36131b36 else 0))) else (if j < 363 then (if j = 360 then 0x88bffebcbfedd514d954e2973dc187580ad else 0) else (if j < 378 then (if j = 363 then 0xe6f630079a633727b57a3bbec2ebea5dd0b else 0) else (if j = 378 then 0x823efed121ffd18470f8f50ebdbdb55c8ab else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j = 393 then 0x803ffb41398db654c52a91512695ec7db22 else 0) else (if j = 402 then 0x800016724167d1fc52508e9716161b94265 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 116 orth unbiased (116 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 4 (fun d => checkPair 116 orth unbiased (116 + (288 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 116 pass both released edge tests. -/
theorem checked : Rows 116 117 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row116

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
