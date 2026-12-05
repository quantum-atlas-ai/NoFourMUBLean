import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row291

private def orth (j : Nat) : Nat := (if j < 231 then (if j < 117 then (if j < 58 then (if j < 25 then (if j < 16 then (if j = 14 then 0xdc3553e979cfd4741fff570e9f951e5735d else 0) else (if j = 16 then 0x877ff3b7944a10664fbe5039a4b9802cfc5 else 0)) else (if j < 43 then (if j = 25 then 0xef79effce8dd1b85449cf04b9f30b75ad98 else 0) else (if j = 43 then 0x873ff4776659547497ab5db7f6795135f45 else 0))) else (if j < 75 then (if j < 67 then (if j = 58 then 0xe5b623397ce4d3341be959104d992d41bff else 0) else (if j = 67 then 0x744015762ad694dea8284d53df7cc3f9d05 else 0)) else (if j < 109 then (if j = 75 then 0x823ff20974577d2493b7255179277b5034f else 0) else (if j = 109 then 0x843ff3a78146d265c3e557bdc515133e776 else 0)))) else (if j < 169 then (if j < 150 then (if j < 124 then (if j = 117 then 0x80fff49d0c447fd377e11c1536a39b43feb else 0) else (if j = 124 then 0x82fff4fd533fbaa3ffc74350f4b3c14b7ca else 0)) else (if j < 163 then (if j = 150 then 0xfb70eff96ce0d6d61421ffc89e95263bdbd else 0) else (if j = 163 then 0xdff33e2d4fcb9fd6406be60bdffd474fd27 else 0))) else (if j < 200 then (if j < 190 then (if j = 169 then 0xdd3533b184cd5314b3ff6b10df651040f5b else 0) else (if j = 190 then 0x8ebff3ff9f5313c40fd752f807b93822f85 else 0)) else (if j < 204 then (if j = 200 then 0x7a7f0641183f7cd35bb9339633efb2493ff else 0) else (if j = 204 then 0xe8f5836189dcd0749bff55cbde696848bc8 else 0))))) else (if j < 289 then (if j < 247 then (if j < 237 then (if j < 235 then (if j = 231 then 0xe3f13345a7cf4ff533ff6c8d1fb14e3ff44 else 0) else (if j = 235 then 0xd479047d2ede56b347ff4493ce60f1583c9 else 0)) else (if j < 245 then (if j = 237 then 0x8c001651b2cd988ebc4d54538ea4a4e9187 else 0) else (if j = 245 then 0xefb0affd66ced755748ee7c77e84f4661bd else 0))) else (if j < 266 then (if j < 258 then (if j = 247 then 0x7f7ff4b561507a42bbdf2d50567b8e61796 else 0) else (if j = 258 then 0x79fff5f93a4c7b530b9e2159b50f59557ef else 0)) else (if j < 287 then (if j = 266 then 0x8d00157e36c9123e3099694fcfb4d9dfd1a else 0) else (if j = 287 then 0xebb78e558bcd9cf60859ffc9bea17f4093d else 0)))) else (if j < 366 then (if j < 336 then (if j < 325 then (if j = 289 then 0x903ff2e387588fa6d7af61b514c5c31cbc3 else 0) else (if j = 325 then 0x8f3ff2f34350d3674bb463f85389623dfb1 else 0)) else (if j < 348 then (if j = 336 then 0xf9f86ffd79cc9596047cf9c70e050b555c8 else 0) else (if j = 348 then 0x82bff4d5333d7c8423d42e50e75fc846781 else 0))) else (if j < 384 then (if j < 371 then (if j = 366 then 0xda37a4a53cdd51943bff3ed07f2138527b4 else 0) else (if j = 371 then 0x847ff44b923311f6bbc3457d12cd434d3f1 else 0)) else (if j < 401 then (if j = 384 then 0xc8b7252122c956742fff48130fb90762b31 else 0) else (if j = 401 then 0xd973130107de56257fff5c569f7cd443367 else 0))))))
private def unbiased (j : Nat) : Nat := (if j = 393 then 0x803e6b4a1475bff4b01a6eade0572b6728b else 0)

private theorem window0 : allNat 16 (fun d => checkPair 291 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 291 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 291 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 291 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 291 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 291 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 291 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 291 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 291 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 291 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 291 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 291 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 291 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 291 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 291 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 291 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 291 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 291 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 291 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 291 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 291 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 291 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 291 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 291 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 291 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 291 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 291. -/
theorem checked : Rows 291 292 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row291

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
