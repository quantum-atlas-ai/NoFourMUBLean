import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row014
private def orth (j : Nat) : Nat := (if j < 222 then (if j < 122 then (if j < 62 then (if j < 46 then (if j < 45 then (if j = 22 then 0x6fc0178d683578840b563f17852f6941bd3 else 0) else (if j = 45 then 0x2fb74abff1a18e54b8f2cbdc6890a393e2 else 0)) else (if j < 57 then (if j = 46 then 0x763def00c6e55c6514dae0134ffcc758125 else 0) else (if j = 57 then 0x1c3874d0c5fa50e523c74a557ffcf73a3a2 else 0))) else (if j < 71 then (if j < 70 then (if j = 62 then 0x2678a3f117ffd0154b9b45d0ee95493d7f8 else 0) else (if j = 70 then 0xe75939bff1cd4a70b9b34bc95b1472e3fa else 0)) else (if j < 105 then (if j = 71 then 0x253c53a3a72bd459033d3bbbf3118941fff else 0) else (if j = 105 then 0x807ff56d39e5d32de12b4c910d2545e459f else 0)))) else (if j < 178 then (if j < 158 then (if j < 141 then (if j = 122 then 0x960077654f12fb45a7715b11a3c3ff313c8 else 0) else (if j = 141 then 0x72bfff54d6e355752528ce939fa86969995 else 0)) else (if j < 172 then (if j = 158 then 0x770015f57b2f79651f6e499216cfa03ef6a else 0) else (if j = 172 then 0x147385efc501d7975f692abff3a0f1627f5 else 0))) else (if j < 193 then (if j < 184 then (if j = 178 then 0x793ffe58d3e696d58d2edf171e0cca51580 else 0) else (if j = 184 then 0x893ff48987e0906e812f698c2e8930da15d else 0)) else (if j < 197 then (if j = 193 then 0x14b7b558c8ffd493cfa735d53f60ef557b8 else 0) else (if j < 211 then (if j = 197 then 0x7e7d8525cfddcefe0900648e4ffd37d1d0d else 0) else (if j = 211 then 0x85fff500fee6d10ed1635c88ccdd47d4235 else 0)))))) else (if j < 292 then (if j < 263 then (if j < 259 then (if j < 236 then (if j = 222 then 0x7ffff4a1bbec8ffebcbe4f123f9519f40d2 else 0) else (if j = 236 then 0x81bfff6924de8dc58949d8131d44875e21f else 0)) else (if j < 261 then (if j = 259 then 0x700016816947b754b338445796976d4cf31 else 0) else (if j = 261 then 0x2f3ce3ad20ffcf15ef8854d28e49522dfe8 else 0))) else (if j < 275 then (if j < 267 then (if j = 263 then 0x2575a4d903ef5224f7ab48d1bffd294fb5c else 0) else (if j = 267 then 0x7b7ffe88f6e6da8584c5ec120ff92d490e2 else 0)) else (if j < 288 then (if j = 275 then 0x550015016d2f3e9533623817c76f6f2a3b2 else 0) else (if j < 291 then (if j = 288 then 0x1abc533bda309776af753df775f57b26fff else 0) else (if j = 291 then 0x24355570e9f951e5735d3e979cfd4741fff else 0))))) else (if j < 353 then (if j < 321 then (if j < 312 then (if j = 292 then 0x29b4b3ff842596790f3d41793361604c7ff else 0) else (if j = 312 then 0x323e82f541ffccc617b3518bdf458e35fc8 else 0)) else (if j < 322 then (if j = 321 then 0x7dfffe6d3fe050a62d0fdd92ade5044a1bb else 0) else (if j = 322 then 0x1cf9b32b9a2256d84395433d63f4fc49bff else 0))) else (if j < 364 then (if j < 354 then (if j = 353 then 0x813fff650ce9d604d8dee48faf3cb457595 else 0) else (if j = 354 then 0x78bfce28c2dd1ee54500dc945ffcea628d6 else 0)) else (if j < 381 then (if j = 364 then 0x843ff41562ef50cf2d03574afe110ceb1b7 else 0) else (if j < 395 then (if j = 381 then 0x213b646917ffcf24cfab38cdbf61634e7cd else 0) else (if j = 395 then 0x6a0017350d26be64f36b3c5964cfb72b3e5 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 381 then (if j < 354 then (if j < 330 then (if j = 62 then 0x800017e24e6f5ee82606922507f60884153 else 0) else (if j = 330 then 0x8000195632741756f2798c24870a216b9f7 else 0)) else (if j < 364 then (if j = 354 then 0x80001655cc7f5ed756e276a366c23a7de0e else 0) else (if j < 374 then (if j = 364 then 0x800017e25575e777b1788ea807f6146b588 else 0) else (if j = 374 then 0x80001bb9e0829469b176a3628825a885585 else 0)))) else (if j < 403 then (if j < 391 then (if j = 381 then 0x80001a7292701cf6ed8797e6575dfb7e571 else 0) else (if j = 391 then 0x803ff7167fa52a657126b5ce2f4e53508de else 0)) else (if j < 404 then (if j = 403 then 0x800019270a86dea325df882b0735fb701a9 else 0) else (if j < 405 then (if j = 404 then 0x803ff3e2b329d87dfaa9bdddeaf9c047d8d else 0) else (if j = 405 then 0x803ff8a916b6d63477666358e7eefa73623 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 14 orth unbiased (14 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 10 (fun d => checkPair 14 orth unbiased (14 + (384 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 14 pass both released edge tests. -/
theorem checked : Rows 14 15 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window368
  · exact window384
end Row014

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
