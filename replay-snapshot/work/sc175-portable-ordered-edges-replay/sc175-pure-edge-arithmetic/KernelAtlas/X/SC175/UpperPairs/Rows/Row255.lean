import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row255
private def orth (j : Nat) : Nat := (if j < 335 then (if j < 282 then (if j < 278 then (if j = 272 then 0x7abff403ae45ffc4c50e53ff43cbd23cd06 else 0) else (if j = 278 then 0x7b7ff4490e4fbf2403b15f9102cfe0423d8 else 0)) else (if j < 307 then (if j = 282 then 0x2af4dcc151487ff4e924f29195036e42566 else 0) else (if j = 307 then 0x84feb4c11063bff37358528f93e38e57bda else 0))) else (if j < 389 then (if j < 387 then (if j = 335 then 0x38f4cc21394efff47169f85383cb455e936 else 0) else (if j = 387 then 0x3539ddd9054cfff4194ef7d4936fa74cd24 else 0)) else (if j < 392 then (if j = 389 then 0x817ffc15a522de2a425957da24f6b4edd58 else 0) else (if j = 392 then 0x83a40ffc992e112693fa141fb5c38c822b0 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 349 then (if j < 322 then (if j < 269 then (if j < 265 then (if j = 264 then 0x8000172d7b856d779de8411ef713126da80 else 0) else (if j = 265 then 0x803ff7e17a5d2806d6e461de497adf79972 else 0)) else (if j < 299 then (if j = 269 then 0x80001811be72ae566df43c61d6c70573e6d else 0) else (if j = 299 then 0x803dc8b8b85ed309bfff3f9c150eaf5d3da else 0))) else (if j < 330 then (if j < 324 then (if j = 322 then 0x803ff4f678816f3749817955f3b6e6b2620 else 0) else (if j = 324 then 0x803ff5699357fb08e5cc2d573943e7356cc else 0)) else (if j < 339 then (if j = 330 then 0x803ffb7dca83884af6084ea8a69373541d5 else 0) else (if j < 342 then (if j = 339 then 0x803f18e7f28dcb8679474efff53a4876956 else 0) else (if j = 342 then 0x80001a1297a9287354e57a6848eaf647945 else 0))))) else (if j < 371 then (if j < 364 then (if j < 361 then (if j = 349 then 0x803ff99ed738e5a8ed4a5e5fb33fc3861e1 else 0) else (if j = 361 then 0x8000162a4e5764f8ae5254e535866d9024b else 0)) else (if j < 370 then (if j = 364 then 0x803ffab9c978540c196242e935eb914da21 else 0) else (if j = 370 then 0x80001b1d4f436688ba48821813bebaa1e47 else 0))) else (if j < 379 then (if j < 373 then (if j = 371 then 0x803cf6fd8e861066a3ed579475e22170fff else 0) else (if j = 373 then 0x803ffaf241a28ed7fd8d531d145f4f77a9f else 0)) else (if j < 382 then (if j = 379 then 0x80346d2702004f5bedc41825567f33a25f0 else 0) else (if j < 405 then (if j = 382 then 0x803ff4956aadfb254db63eac91b3c49d597 else 0) else (if j = 405 then 0x803e994220a240167b681f2eb5167e74f03 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 9 (fun d => checkPair 255 orth unbiased (255 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 255 pass both released edge tests. -/
theorem checked : Rows 255 256 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row255

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
