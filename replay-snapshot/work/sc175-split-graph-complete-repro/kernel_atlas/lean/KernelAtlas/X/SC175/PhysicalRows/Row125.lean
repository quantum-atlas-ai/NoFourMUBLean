import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row125

private def orth (j : Nat) : Nat := (if j < 146 then (if j < 52 then (if j < 34 then (if j < 20 then (if j < 10 then (if j = 3 then 0x8d40140552eb51049bca50cfff2931433b7 else 0) else (if j = 10 then 0xa200142a27e5cbcda9127048ff255adb520 else 0)) else (if j < 28 then (if j = 20 then 0x1534c5293543bff2dbbf1c16377b8c463ab else 0) else (if j = 28 then 0x7680147554ed8af5b7bd4bce6ead89397d1 else 0))) else (if j < 39 then (if j < 37 then (if j = 34 then 0x904015f96cdc557d94e955cfadb112da9c8 else 0) else (if j = 37 then 0x93801551bfea8f5dace358cacf0534da594 else 0)) else (if j < 50 then (if j = 39 then 0x287543d14649fff3f3a5191789633a3f396 else 0) else (if j = 50 then 0x5f4013d33c3ed049079050f9d32d94417bc else 0)))) else (if j < 108 then (if j < 73 then (if j < 61 then (if j = 52 then 0x9140137d4dee0d95c7d25a901ebd5d2a3e1 else 0) else (if j = 61 then 0xcabb2ffd3ae4c9e5cd24d20bed04aa54ebb else 0)) else (if j < 101 then (if j = 73 then 0x8740144f3a5153265fa55d76e6a16b35336 else 0) else (if j = 101 then 0x14b244f95728fff40fc6390f86e7d532fcb else 0))) else (if j < 140 then (if j < 121 then (if j = 108 then 0xe1771f054eedd325ac9dffcb3e615531d9b else 0) else (if j = 121 then 0xa8c0256e40eb0dfcec9e4952cffd2cebcd5 else 0)) else (if j < 143 then (if j = 140 then 0xdb8044d7a2bbf8337ff38095747e83d3de else 0) else (if j = 143 then 0xdc7e8ffd3beacc45e4e0ef0a3e00de44a32 else 0))))) else (if j < 246 then (if j < 232 then (if j < 219 then (if j < 207 then (if j = 146 then 0xdef5fffd07e851f4ecffd48bef3c9b621ff else 0) else (if j = 207 then 0x8a4113bd8be30cf563d25ccabffd6f45361 else 0)) else (if j < 227 then (if j = 219 then 0xef32aff4f0f1d63500a7f04b8ffcd947991 else 0) else (if j = 227 then 0x16f185cd7d367b93ab94395275f7823d7ff else 0))) else (if j < 242 then (if j < 241 then (if j = 232 then 0x6b0014e32c2fd33823a249bd23852d5a792 else 0) else (if j = 241 then 0xdf37fffd44ed503528bbf508ee3cf3491f8 else 0)) else (if j < 244 then (if j = 242 then 0x26b8c2f584353ff4dfb5358e4993b736354 else 0) else (if j = 244 then 0x7b8014ef4b3b962603aa46f6c6c5403bf99 else 0)))) else (if j < 300 then (if j < 285 then (if j < 262 then (if j = 246 then 0xf3375fc49ff7555560e6e0cfaffc944c5bf else 0) else (if j = 262 then 0x70c0140b374e9486d79057716635ae2b7a4 else 0)) else (if j < 293 then (if j = 285 then 0xb5c3b4ca31dc915db0aa650fcffcffe20e9 else 0) else (if j = 293 then 0x5bc2243f55331318379344b6c43d893abff else 0))) else (if j < 356 then (if j < 320 then (if j = 300 then 0xa2c0150a22e1d2fcd8b04b570e3522f50df else 0) else (if j = 320 then 0xbcc6e60299ce4edb48ef6714affd4ccc09f else 0)) else (if j < 365 then (if j = 356 then 0x9600131598e34ce60fc46b0c1f457f30b81 else 0) else (if j < 376 then (if j = 365 then 0x810103e548ee93c517854f552cf1383fbff else 0) else (if j = 376 then 0x9f801485e8f2121e7c6e47525f2cd7fcd29 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 348 then (if j = 255 then 0x80001392644af3a8ea1a771d9726c47edc3 else 0) else (if j = 348 then 0x803ff929ea53ec99595f754d277afc6dac9 else 0)) else (if j < 394 then (if j = 392 then 0x803ffbe249276152cf595e95c9f1c8c49d4 else 0) else (if j < 403 then (if j = 394 then 0x803ff73f064ddf4819fabb971b49de3f1f5 else 0) else (if j = 403 then 0x803eb88eec7038f1a93783cb48bbff7852f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 125 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 125 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 125 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 125 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 125 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 125 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 125 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 125 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 125 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 125 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 125 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 125 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 125 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 125 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 125 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 125 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 125 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 125 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 125 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 125 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 125 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 125 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 125 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 125 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 125 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 125 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 125. -/
theorem checked : Rows 125 126 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row125

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
