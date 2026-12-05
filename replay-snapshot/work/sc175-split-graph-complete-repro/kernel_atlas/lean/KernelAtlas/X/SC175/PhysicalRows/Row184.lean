import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row184

private def orth (j : Nat) : Nat := (if j < 191 then (if j < 109 then (if j < 43 then (if j < 25 then (if j < 16 then (if j = 14 then 0x773ff698c2e8930da15d48987e0906e812f else 0) else (if j = 16 then 0x1ef6a4f7ff4b4fbe151839f9d42152fbd33 else 0)) else (if j < 35 then (if j = 25 then 0x8f00170baa493a63090945b8d403f34a940 else 0) else (if j = 35 then 0xf6da497a25b10631fff2dfe93296f5f3ab else 0))) else (if j < 77 then (if j < 58 then (if j = 43 then 0x13f33643ff3f134dd8cb3a795414eff81ad else 0) else (if j = 58 then 0x7f3ff65cfcf48f7d694a659c9c9110eb4c1 else 0)) else (if j < 97 then (if j = 77 then 0x80fffde8956657ae2d52e91783f54ce2d10 else 0) else (if j = 97 then 0x6bfffd910d619f1da4aec413a6a0d5f5563 else 0)))) else (if j < 163 then (if j < 150 then (if j < 149 then (if j = 109 then 0x1c73c54bca38936ee1143d7ff3c911e1d83 else 0) else (if j = 149 then 0xe6c84eb8a329424cbff33b772857e90f5a else 0)) else (if j < 155 then (if j = 150 then 0x6940175f9b383c9450d222bcb45798505be else 0) else (if j = 155 then 0x7f7ffe2ce55b9a9d8d15d7d63634f6e7d1c else 0))) else (if j < 177 then (if j < 169 then (if j = 163 then 0x69c01533874bba746d3c2f77a44b8570173 else 0) else (if j = 169 then 0x71ffc63c8cffd20e253d50185de0ceff4f8 else 0)) else (if j < 190 then (if j = 177 then 0x7e3ffd0113601b7d8914db56753531d2165 else 0) else (if j = 190 then 0x15b5a54bff2fd49e75092fbaf53506fa158 else 0))))) else (if j < 289 then (if j < 231 then (if j < 210 then (if j < 204 then (if j = 191 then 0x81fffe8479551fde3907f1cb64f14df8d17 else 0) else (if j = 204 then 0x7c7ff6b8f8d9cdad49c757148ce545f3511 else 0)) else (if j < 230 then (if j = 210 then 0xe3124efb85012436fcd3875a4511a667ff else 0) else (if j = 230 then 0x1135f413ae4690c4a7ff3e3642557977fb7 else 0))) else (if j < 245 then (if j < 235 then (if j = 231 then 0x7e3e95b8adedce9de5cc53d0fe110fffd10 else 0) else (if j = 235 then 0x793ff7311ff7d38d28b355676ca511ca0d2 else 0)) else (if j < 287 then (if j = 245 then 0x6f8016b7bc413dd299102dff3383b95b151 else 0) else (if j = 287 then 0x7c401753a32e36a4d53231fa75b76c52172 else 0)))) else (if j < 336 then (if j < 299 then (if j < 290 then (if j = 289 then 0x3174052be956113ca5384f6fb4c15affd3f else 0) else (if j = 290 then 0x1336438fb067ce83bbf9367ff2858d4ffbc else 0)) else (if j < 325 then (if j = 299 then 0x27714573e840166ce11e467095cd0effd5f else 0) else (if j = 325 then 0x21b854c7ff48509e49144d3a531913fa165 else 0))) else (if j < 358 then (if j < 344 then (if j = 336 then 0x888017dbb13039a37921397e54b3ad44d49 else 0) else (if j = 344 then 0x1037439bd46cd112f7c63b7f542910417ff else 0)) else (if j < 371 then (if j = 358 then 0x757d9e1cba5d1ddd810ed14f86411dffd16 else 0) else (if j < 384 then (if j = 371 then 0x25385507b34e8f8ef11e40bff34d75dd143 else 0) else (if j = 384 then 0x6f7ff724d0f0549df8df38a28df10fd2d21 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 344 then (if j < 327 then (if j = 16 then 0x8000187dbe8f9bd74257721e88ea1e63e6b else 0) else (if j < 333 then (if j = 327 then 0x803ffc9943b622f60110676d45a1777a2c9 else 0) else (if j = 333 then 0x80001c0d24a1d477a6239c5b7859ae79e2d else 0))) else (if j < 392 then (if j < 390 then (if j = 344 then 0x800015d1f55ea3db121c83dae83a338c9d0 else 0) else (if j = 390 then 0x80001a3dc2c65f9738d0741e0a8a1a6a5eb else 0)) else (if j < 394 then (if j = 392 then 0x8038cbc0015e2617576154e70736b530af8 else 0) else (if j = 394 then 0x8000170f158fd9563dc66169388e0959658 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 184 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 184 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 184 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 184 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 184 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 184 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 184 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 184 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 184 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 184 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 184 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 184 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 184 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 184 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 184 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 184 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 184 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 184 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 184 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 184 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 184 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 184 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 184 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 184 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 184 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 184 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 184. -/
theorem checked : Rows 184 185 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row184

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
