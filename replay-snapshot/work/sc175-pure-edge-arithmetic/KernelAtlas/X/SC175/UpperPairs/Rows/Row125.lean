import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row125
private def orth (j : Nat) : Nat := (if j < 244 then (if j < 219 then (if j < 146 then (if j < 143 then (if j = 140 then 0xdb8044d7a2bbf8337ff38095747e83d3de else 0) else (if j = 143 then 0xdc7e8ffd3beacc45e4e0ef0a3e00de44a32 else 0)) else (if j < 207 then (if j = 146 then 0xdef5fffd07e851f4ecffd48bef3c9b621ff else 0) else (if j = 207 then 0x8a4113bd8be30cf563d25ccabffd6f45361 else 0))) else (if j < 232 then (if j < 227 then (if j = 219 then 0xef32aff4f0f1d63500a7f04b8ffcd947991 else 0) else (if j = 227 then 0x16f185cd7d367b93ab94395275f7823d7ff else 0)) else (if j < 241 then (if j = 232 then 0x6b0014e32c2fd33823a249bd23852d5a792 else 0) else (if j < 242 then (if j = 241 then 0xdf37fffd44ed503528bbf508ee3cf3491f8 else 0) else (if j = 242 then 0x26b8c2f584353ff4dfb5358e4993b736354 else 0))))) else (if j < 300 then (if j < 262 then (if j < 246 then (if j = 244 then 0x7b8014ef4b3b962603aa46f6c6c5403bf99 else 0) else (if j = 246 then 0xf3375fc49ff7555560e6e0cfaffc944c5bf else 0)) else (if j < 285 then (if j = 262 then 0x70c0140b374e9486d79057716635ae2b7a4 else 0) else (if j < 293 then (if j = 285 then 0xb5c3b4ca31dc915db0aa650fcffcffe20e9 else 0) else (if j = 293 then 0x5bc2243f55331318379344b6c43d893abff else 0)))) else (if j < 356 then (if j < 320 then (if j = 300 then 0xa2c0150a22e1d2fcd8b04b570e3522f50df else 0) else (if j = 320 then 0xbcc6e60299ce4edb48ef6714affd4ccc09f else 0)) else (if j < 365 then (if j = 356 then 0x9600131598e34ce60fc46b0c1f457f30b81 else 0) else (if j < 376 then (if j = 365 then 0x810103e548ee93c517854f552cf1383fbff else 0) else (if j = 376 then 0x9f801485e8f2121e7c6e47525f2cd7fcd29 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 348 then (if j = 255 then 0x80001392644af3a8ea1a771d9726c47edc3 else 0) else (if j = 348 then 0x803ff929ea53ec99595f754d277afc6dac9 else 0)) else (if j < 394 then (if j = 392 then 0x803ffbe249276152cf595e95c9f1c8c49d4 else 0) else (if j < 403 then (if j = 394 then 0x803ff73f064ddf4819fabb971b49de3f1f5 else 0) else (if j = 403 then 0x803eb88eec7038f1a93783cb48bbff7852f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 125 orth unbiased (125 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 11 (fun d => checkPair 125 orth unbiased (125 + (272 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 125 pass both released edge tests. -/
theorem checked : Rows 125 126 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row125

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
