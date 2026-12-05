import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row016

private def orth (j : Nat) : Nat := (if j < 211 then (if j < 111 then (if j < 57 then (if j < 12 then (if j < 6 then (if j = 4 then 0xa04014ad0ef28eee9d68595d3e4902de4ba else 0) else (if j = 6 then 0x807ff5d79942394451412bf934875570588 else 0)) else (if j < 22 then (if j = 12 then 0x7dfff56b784cf50505693d71d5776475559 else 0) else (if j = 22 then 0xf5773f2c7d50593ed131ffd5147503f3cc2 else 0))) else (if j < 80 then (if j < 62 then (if j = 57 then 0x83bff3e77b561834539d50b713814b6d76d else 0) else (if j = 62 then 0x81bff35bb46215230fd8447c03392e60bb1 else 0)) else (if j < 100 then (if j = 80 then 0x78401590cdd9d32de5bd4bd3ee70eff353c else 0) else (if j < 105 then (if j = 100 then 0xa14015dceef8164e1ccf4da39e54b9d40f3 else 0) else (if j = 105 then 0xd5bb0487e13b973f2cd336baa64ce9ffd02 else 0))))) else (if j < 158 then (if j < 122 then (if j < 118 then (if j = 111 then 0x7dc015387cf3985e395549964f9490ed94a else 0) else (if j = 118 then 0x833ff6f391473453d55d4e787503904d13b else 0)) else (if j < 145 then (if j = 122 then 0xeb7c9ffcf94317ff6ca2e99a763c33f6d16 else 0) else (if j = 145 then 0x8cbff60baf53fba20d4347fd933fc14dd40 else 0))) else (if j < 193 then (if j < 184 then (if j = 158 then 0xe5fa9f24c3425f9e88d1f30ff620beffcf0 else 0) else (if j = 184 then 0xe176a39f9d42152fbd334f7ff4b4fbe1518 else 0)) else (if j < 197 then (if j = 193 then 0x863ff4a3842a1ae457e94375e2c9309af48 else 0) else (if j < 203 then (if j = 197 then 0xf0b9a34bfd504d0ffd225b7f82c111f9cf2 else 0) else (if j = 203 then 0xa38114a8baffd33e89485a1bce689ff4ccf else 0)))))) else (if j < 291 then (if j < 261 then (if j < 225 then (if j < 222 then (if j = 211 then 0xcfb984f79f3f164f9cdc3dbff538e1de961 else 0) else (if j = 222 then 0xd974242fd652d28df1305a7444ed21ffcf8 else 0)) else (if j < 259 then (if j = 225 then 0x79fff79f6f38352489563afb85633249dad else 0) else (if j = 259 then 0xe4797e58ab4aa13f08c1ffce344120f551a else 0))) else (if j < 265 then (if j < 263 then (if j = 261 then 0x8c7ff3638c7298035b7c4b3f3461214778b else 0) else (if j = 263 then 0x85bff34fab4c95343bef49f851d56c83f64 else 0)) else (if j < 270 then (if j = 265 then 0x8900160d0edbd49dd144499d6dd117d5524 else 0) else (if j < 275 then (if j = 270 then 0x8cbff4b7865d3783a57849f5d3d79170d34 else 0) else (if j = 275 then 0xe5b10eb882575c1dd93be3d3f5650cffcce else 0))))) else (if j < 364 then (if j < 312 then (if j < 304 then (if j = 291 then 0x78fff5039a4b9802cfc53b7944a10664fbe else 0) else (if j = 304 then 0x853fa7a7a035b7733d5b3e3ff4c76b43d5f else 0)) else (if j < 330 then (if j = 312 then 0x8efd73577d6f96736faf483ff33d6d53359 else 0) else (if j = 330 then 0xe1b8b4b7ff47cebf38fc3efc24b143fecd9 else 0))) else (if j < 381 then (if j < 374 then (if j = 364 then 0xdeb8f3fbf744d3df98d64c3d842cc2ffd2d else 0) else (if j = 374 then 0xe7f15ef05e499e6ead2fffd1546d45eccd9 else 0)) else (if j < 395 then (if j = 381 then 0x87bfc403a74bd6431bff38be226d5f77f63 else 0) else (if j < 403 then (if j = 395 then 0xfcb2effc9049179f8cf1f71c34c488f88c7 else 0) else (if j = 403 then 0xcdf545a34e53111f9109473ff4755ac4d5a else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 395 then (if j < 381 then (if j = 184 then 0x80001721e88ea1e63e6b87dbe8f9bd74257 else 0) else (if j = 381 then 0x80001a421494dc57ad59875cc9ddd9779ea else 0)) else (if j < 405 then (if j = 395 then 0x800016894f94a606dea66e5fd8ca1e70639 else 0) else (if j = 405 then 0x803ff41591a2e9431b85bd5f65996ba999f else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 16 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 16 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 16 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 16 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 16 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 16 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 16 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 16 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 16 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 16 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 16 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 16 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 16 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 16 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 16 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 16 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 16 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 16 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 16 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 16 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 16 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 16 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 16 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 16 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 16 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 16 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 16. -/
theorem checked : Rows 16 17 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row016

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
