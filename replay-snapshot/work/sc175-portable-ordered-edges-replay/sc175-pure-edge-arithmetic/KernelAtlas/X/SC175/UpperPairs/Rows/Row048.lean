import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row048
private def orth (j : Nat) : Nat := (if j < 218 then (if j < 134 then (if j < 126 then (if j < 86 then (if j = 79 then 0x1837d508b8e75723e3ff2ed81f6ceb4b7d1 else 0) else (if j < 120 then (if j = 86 then 0x74401ce8c1dd62b5ccf3d795ef14f35ed12 else 0) else (if j = 120 then 0x9ac01cccf0dba655a8a0ef93ff256a4cc9d else 0))) else (if j < 131 then (if j < 130 then (if j = 126 then 0x85bff6ad2a4732b5a77b4a97257b8b4a353 else 0) else (if j = 130 then 0x7ffff8d4fc3e73a3d7a74696034fc450bae else 0)) else (if j < 132 then (if j = 131 then 0x1b34e5d895df1853d7ff1c983f8d0c5ff9e else 0) else (if j = 132 then 0x2ff761d2ff38daff8a43ace0ffcb7fa597 else 0)))) else (if j < 183 then (if j < 159 then (if j < 139 then (if j = 134 then 0x1274c65929e20fdf90d75a8cbffcbace9d7 else 0) else (if j = 139 then 0x2ab7c4850edf1294b7ff30933f59594bfab else 0)) else (if j < 174 then (if j = 159 then 0x81be540fff3fd39507843975d749911b3f0 else 0) else (if j = 174 then 0x85801bc523d5e066dcd8d2150eb15d4d928 else 0))) else (if j < 205 then (if j < 189 then (if j = 183 then 0x87fff751282bb3f5d3a45c5303e3d33cba1 else 0) else (if j = 189 then 0x25b70440ece79334cfff4294ffb11e38bbc else 0)) else (if j < 217 then (if j = 205 then 0x853fb2dbe33913b683a845f965fd4a22fff else 0) else (if j = 217 then 0x88bff688ea3f77e4f3bc3455f633d44535b else 0))))) else (if j < 284 then (if j < 264 then (if j < 240 then (if j = 218 then 0x7f7e7417d22e14c6279c3afc051511403ff else 0) else (if j < 253 then (if j = 240 then 0x7b7ff8f1074eb143d37b3c5ac3bb685afa3 else 0) else (if j = 253 then 0x2a735568d4d15794c3e444977ffd0852b26 else 0))) else (if j < 272 then (if j < 269 then (if j = 264 then 0x9b0867924e4992f384a31d73f448fffd68 else 0) else (if j = 269 then 0x75f7989be1d98f009f2b13ee1ca7e9a42 else 0)) else (if j < 280 then (if j = 272 then 0x7a3fc517ff24952477bb30be8668ec44bbd else 0) else (if j = 280 then 0x970462555edd07f947f3f8efffcbae99b3 else 0)))) else (if j < 314 then (if j < 311 then (if j < 296 then (if j = 284 then 0x96843c652bd026669471dbd2affd8c4f89f else 0) else (if j = 296 then 0x8bbff840c527397523af4c16f2cbf134bec else 0)) else (if j < 313 then (if j = 311 then 0x83c01d7d44e05d06447dee11be314b41d4f else 0) else (if j = 313 then 0x7bbff5d90656366463af22984793775a32f else 0))) else (if j < 369 then (if j < 328 then (if j = 314 then 0x83fe544fff321135c3a3347aa6a96328fd4 else 0) else (if j = 328 then 0x7cfff7acb14ef853dfad191c95fb7a50b98 else 0)) else (if j < 396 then (if j = 369 then 0x2a757524f4e71494abb53396ed9155433ff else 0) else (if j = 396 then 0x2f74d5d108cf5394afe43a542ffd4c5d317 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j < 296 then (if j = 280 then 0x800017822a8ca0b6edfd752a3691f675a18 else 0) else (if j = 296 then 0x80001549d19d2567e21b6ce599598e93dc1 else 0)) else (if j < 405 then (if j = 403 then 0x803ffcfb6e9ad473bcb36c6f47091d71ab6 else 0) else (if j = 405 then 0x80001591ca7a9a775f6a6525e565e7882ae else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 48 orth unbiased (48 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 8 (fun d => checkPair 48 orth unbiased (48 + (352 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 48 pass both released edge tests. -/
theorem checked : Rows 48 49 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window304
  · exact window320
  · exact window336
  · exact window352
end Row048

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
