import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row285

private def orth (j : Nat) : Nat := (if j < 187 then (if j < 103 then (if j < 60 then (if j < 30 then (if j < 23 then (if j = 11 then 0x82bff47f705094d4dbab46b3d389797bb60 else 0) else (if j = 23 then 0x17bffe4ce644d9af1914fa50f54508e9509 else 0)) else (if j < 33 then (if j = 30 then 0x7201763c7df6d1cdf18140139ecce6ffd30 else 0) else (if j = 33 then 0x81bff5e7644af74405833bf6451f6b6b94d else 0))) else (if j < 85 then (if j < 65 then (if j = 60 then 0x5d001650fdf54a8ea14a419c8e1550e78bf else 0) else (if j = 65 then 0x9f81295401bf73d3ba82369e6daf0e758f0 else 0)) else (if j < 86 then (if j = 85 then 0x85bff60763385864bf8740b004e12a89777 else 0) else (if j < 96 then (if j = 86 then 0x10fd4f39153d967ffcc2ee9a658480eb112 else 0) else (if j = 96 then 0x48449610d5ffce1e313c531cbd64fefb4a6 else 0))))) else (if j < 135 then (if j < 125 then (if j < 120 then (if j = 103 then 0x343915db6b3d91bf1948433ff4453ccd573 else 0) else (if j = 120 then 0xf368f00a743188f2d3affd3c51900ec0cf else 0)) else (if j < 126 then (if j = 125 then 0x4a43b650fcffcffe20e94ca31dc915db0aa else 0) else (if j < 130 then (if j = 126 then 0x893e57df5b42bac2e93e3a3ff407794159a else 0) else (if j = 130 then 0x823ff6d7a5427c82414434bb3423c55e535 else 0)))) else (if j < 174 then (if j < 152 then (if j = 135 then 0x86fff40ba25c0f1423f437f8a2a59673b8a else 0) else (if j = 152 then 0x35f5d593cb49514da53044f2857935ffd33 else 0)) else (if j < 181 then (if j = 174 then 0x1d37de48de511a3e6d0ed7535630e8ffcfa else 0) else (if j < 183 then (if j = 181 then 0x1db9649ff2424c6f254e467b440540ffcf4 else 0) else (if j = 183 then 0x7cfe879f7f4cbb417d5651fff3bfb838d2f else 0)))))) else (if j < 278 then (if j < 240 then (if j < 215 then (if j < 194 then (if j = 187 then 0xc2c6c85401f7fd8145e2291aff138e5cce9 else 0) else (if j = 194 then 0x2c7f057bf31c94affcf4203fb5d8eefc131 else 0)) else (if j < 217 then (if j = 215 then 0x873ff5a36c2656e4c3f52bb37391779c351 else 0) else (if j < 221 then (if j = 217 then 0x917ff89b922d3a23212a38bca4fbbf3e95b else 0) else (if j = 221 then 0x303c95bfcb2fd26f7d023cbff40cd5e9d90 else 0)))) else (if j < 254 then (if j < 248 then (if j = 240 then 0x883ff62b813ffcf395421f3b7443746cd95 else 0) else (if j = 248 then 0x8bfff4e39761d08327da313c34196750fc8 else 0)) else (if j < 256 then (if j = 254 then 0x6f019628dce4cc3d8de24f50fded2dffd0c else 0) else (if j < 276 then (if j = 256 then 0x237894d7d641cd6fa130467ff34913ef546 else 0) else (if j = 276 then 0xb448e79401c1b4450291335bfe26ed72934 else 0))))) else (if j < 313 then (if j < 296 then (if j < 284 then (if j = 278 then 0x873ff5838f51d5a36f963877e5191962fb7 else 0) else (if j = 284 then 0x93a3e2c905813ff9162ffd6135d3aee0d7 else 0)) else (if j < 307 then (if j = 296 then 0x847ff72b944939328d4853f7e44fd94c515 else 0) else (if j < 311 then (if j = 307 then 0x8dff950faf46d2b327ff2bf7f3b54379fba else 0) else (if j = 311 then 0x1a3b4e8cbd40dfdf50cbf74b056104ffd19 else 0)))) else (if j < 341 then (if j < 328 then (if j = 313 then 0x933ff83b89273b73b1291dbf251f724dda8 else 0) else (if j = 328 then 0x943ff70b813079e4893c1eb7d5d3706219c else 0)) else (if j < 349 then (if j = 341 then 0x3a3b159be83994de88de38b7a56ce7ffd63 else 0) else (if j < 352 then (if j = 349 then 0x2c3ad59bce3d0eaf8d0c307ff46d44eed26 else 0) else (if j = 352 then 0x75c016b8a3ee918e4d4a32198e990eee534 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 352 then (if j = 296 then 0x8000153d328ce5694aa45fda6a4d9a93662 else 0) else (if j = 352 then 0x80001a4a3584e1e64d7575e127b6506be2a else 0)) else (if j < 391 then (if j = 385 then 0x803ff01ed0960edef2282d943c011ee2660 else 0) else (if j < 405 then (if j = 391 then 0x800016debd2d75f9691e4ca6298a578b188 else 0) else (if j = 405 then 0x8000158d9ea6e0c4c728629d290e6172a37 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 285 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 285 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 285 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 285 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 285 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 285 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 285 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 285 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 285 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 285 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 285 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 285 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 285 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 285 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 285 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 285 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 285 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 285 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 285 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 285 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 285 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 285 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 285 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 285 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 285 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 285 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 285. -/
theorem checked : Rows 285 286 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row285

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
