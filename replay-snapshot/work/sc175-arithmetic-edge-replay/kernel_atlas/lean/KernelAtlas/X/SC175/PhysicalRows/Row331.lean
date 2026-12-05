import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row331

private def orth (j : Nat) : Nat := (if j = 324 then 0xb5cd3de16b5194f3ab9db16184c001d0eb0 else 0)
private def unbiased (j : Nat) : Nat := (if j < 201 then (if j < 64 then (if j < 41 then (if j < 19 then (if j = 9 then 0x803ffdb1515c34f4257ccc95c4574f88cec else 0) else (if j < 40 then (if j = 19 then 0x803ffead534e70359561c156a4775e8290c else 0) else (if j = 40 then 0x803ff6c3663e518c75ba40f3468d80f7cc6 else 0))) else (if j < 44 then (if j = 41 then 0x803ff8ab432f0bcc4a0832312789c4f50ac else 0) else (if j < 63 then (if j = 44 then 0x803ffd761283f31288afc90f52ef4f99d76 else 0) else (if j = 63 then 0x803ffce0de347756b1f8d29b860b1b76c86 else 0)))) else (if j < 115 then (if j < 85 then (if j = 64 then 0x803ff755a0e1519333212f130ca57894722 else 0) else (if j < 88 then (if j = 85 then 0x80001985e274a3074de9661ee97dc0a51c8 else 0) else (if j = 88 then 0x803ff53b3d63995d50fe57b514e119f3533 else 0))) else (if j < 154 then (if j = 115 then 0x803ff2b74c85dc8c49176f726408fef1558 else 0) else (if j < 192 then (if j = 154 then 0x803ff50d36ce1685df704cd72d2d1383eee else 0) else (if j = 192 then 0x803ff7277d3c158bfd744470a69569f94f2 else 0))))) else (if j < 340 then (if j < 323 then (if j < 220 then (if j = 201 then 0x803ffce98f6a3813892bd493940f238d919 else 0) else (if j < 249 then (if j = 220 then 0x803ff6272a4c54fd95684c7505f562e3113 else 0) else (if j = 249 then 0x8000189df96558699261802916294db55c3 else 0))) else (if j < 326 then (if j = 323 then 0x803ff5315bdad4d5a33a45963cfd3380714 else 0) else (if j < 333 then (if j = 326 then 0x803ff84775308bfba210392f578dc6f44ae else 0) else (if j = 333 then 0x803fff7c74b88fa5d65be4eb77b9286f4e3 else 0)))) else (if j < 355 then (if j < 348 then (if j = 340 then 0x803ffd04811332d9666cccdff7071967457 else 0) else (if j < 350 then (if j = 348 then 0x803ff4cae210bef8fd7d4b1789fbf569d41 else 0) else (if j = 350 then 0x803ff3ab396f1dfcf10568b4c49103e1d63 else 0))) else (if j < 387 then (if j = 355 then 0x800019c16547231a4e4ba453651e6d9c614 else 0) else (if j < 393 then (if j = 387 then 0x800018b13660a5d9626797d8050e7e9dde9 else 0) else (if j = 393 then 0x803ffc7140413270d744335886ada9b0795 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 331 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 331 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 331 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 331 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 331 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 331 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 331 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 331 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 331 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 331 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 331 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 331 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 331 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 331 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 331 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 331 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 331 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 331 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 331 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 331 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 331 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 331 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 331 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 331 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 331 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 331 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 331. -/
theorem checked : Rows 331 332 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row331

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
