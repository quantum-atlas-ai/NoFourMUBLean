import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row045

private def orth (j : Nat) : Nat := (if j < 177 then (if j < 84 then (if j < 59 then (if j < 14 then (if j < 2 then (if j = 0 then 0x3f073b4e5f30b7e7e0c6f4ede3941ffc88 else 0) else (if j = 2 then 0x7f4014a7754b90cf19624abcf4ed66dc0f7 else 0)) else (if j < 58 then (if j = 14 then 0xfd7b72cbdc6890a393e24abff1a18e54b8f else 0) else (if j = 58 then 0xf9b3b4239c8cd382136c4a7ff5413e20fc7 else 0))) else (if j < 75 then (if j < 67 then (if j = 59 then 0x70c0bffcaf58d21e513af4d5f4393dee4cb else 0) else (if j = 67 then 0x838013fbc05b8dce59615b7773c951f88f6 else 0)) else (if j < 77 then (if j = 75 then 0x6880fffd134e16ce04cad7971644b6f4d17 else 0) else (if j = 77 then 0x824163af1e497ff4f1982b74042b2f8cda6 else 0)))) else (if j < 147 then (if j < 117 then (if j < 97 then (if j = 84 then 0x23cc4ccbaf18caffd843e930ffd3cf1cd3 else 0) else (if j = 97 then 0xab0445bf65457ff2d56248fdf387a54bd4a else 0)) else (if j < 128 then (if j = 117 then 0x8042affd224f8fedb535d860f638cdd94cf else 0) else (if j = 128 then 0x7b74551ffac6efc1826696dde57bfc014 else 0))) else (if j < 160 then (if j < 155 then (if j = 147 then 0x4ec649929d1869db69674879d0da9ffcca else 0) else (if j = 155 then 0x8f40152b7c383fe3817b37bab4339069536 else 0)) else (if j < 169 then (if j = 160 then 0x7c8013fb6b648d2e69995ef94415b0dd0c7 else 0) else (if j = 169 then 0xfff9923ba89552b4333e653ff369a02535f else 0))))) else (if j < 250 then (if j < 231 then (if j < 204 then (if j < 191 then (if j = 177 then 0x868374976046fff3fd6230f6c3c75e81d7c else 0) else (if j = 191 then 0x9542e6075d2bfff4c143207a550f296a1c6 else 0)) else (if j < 229 then (if j = 204 then 0xed2ff49f65839382938a45bff4759933f66 else 0) else (if j = 229 then 0x671d41077f7114eb5e755ccbffcfbf3d15 else 0))) else (if j < 237 then (if j < 235 then (if j = 231 then 0xf9f0324f789cd0c4536261bff311d827f40 else 0) else (if j = 235 then 0xecbf8493cf531302ffd34177a3ad1e5e7ff else 0)) else (if j < 247 then (if j = 237 then 0x960014ab924ad34e4952597964511fe3145 else 0) else (if j = 247 then 0x79401f1d2757d3fd4124e2d9b5c50bd410e else 0)))) else (if j < 279 then (if j < 258 then (if j < 251 then (if j = 250 then 0x6b8014f3c34f106e313344b5b56535fd910 else 0) else (if j = 251 then 0x1a39f48516ffcf0ee1225c604e6118dfc5c else 0)) else (if j < 266 then (if j = 258 then 0x8a801f68f1644d2dd55de620b42522d74d5 else 0) else (if j = 266 then 0x9b8013477e5bce4f3193613ee33970d78f2 else 0))) else (if j < 337 then (if j < 302 then (if j = 279 then 0x7c00b30f5152bff3a9b83f757397738d51d else 0) else (if j = 302 then 0x6d83f4ade2cd8dce8064434f2142ffd32 else 0)) else (if j < 358 then (if j = 337 then 0x9bc214c76f557ff2617453f9b2f7d55a51b else 0) else (if j < 388 then (if j = 358 then 0xaa42765f612bfdc3f58035bff4bf474ed79 else 0) else (if j = 388 then 0xa04254cf515111ff0d554dfff45145c6957 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 348 then (if j < 339 then (if j = 250 then 0x80001ab9666ee49841d99f1af7c28a601dc else 0) else (if j = 339 then 0x80001a2a897a1ba4fe0c98e4961e845e1d1 else 0)) else (if j < 366 then (if j = 348 then 0x800015bdf655eec7aa6f7cdaf7baca6f9e8 else 0) else (if j = 366 then 0x80001a25af6b2157d213a058f83a7d84d53 else 0))) else (if j < 392 then (if j < 388 then (if j = 385 then 0x8003739f7382401a76ff95e0c5f9869364d else 0) else (if j = 388 then 0x8000195a2c776aa459e09c95885e84755c5 else 0)) else (if j < 397 then (if j = 392 then 0x8035fbc6018a9fe006e5becb89f5fd9557f else 0) else (if j = 397 then 0x803d0ebdc46ed8ba5cb0ffe23486353dd92 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 45 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 45 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 45 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 45 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 45 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 45 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 45 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 45 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 45 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 45 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 45 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 45 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 45 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 45 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 45 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 45 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 45 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 45 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 45 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 45 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 45 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 45 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 45 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 45 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 45 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 45 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 45. -/
theorem checked : Rows 45 46 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row045

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
