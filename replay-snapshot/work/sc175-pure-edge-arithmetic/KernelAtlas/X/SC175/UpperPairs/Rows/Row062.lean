import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row062
private def orth (j : Nat) : Nat := (if j < 237 then (if j < 163 then (if j < 117 then (if j < 75 then (if j = 67 then 0x8b40157d8cecd31ee07a3f913f10c0f818c else 0) else (if j < 109 then (if j = 75 then 0x88bff4b15e3eb6c593ac3f51f7cb9f43346 else 0) else (if j = 109 then 0x7b3ff467a62d14a5b3d73f3f1664de44f8a else 0))) else (if j < 150 then (if j < 124 then (if j = 117 then 0x847ff6a111307a647bc22d16560bab37bdb else 0) else (if j = 124 then 0x887ff7a53f2cf434e7a8569223cbd13e3c9 else 0)) else (if j < 160 then (if j = 150 then 0xf4f3ae912ff75995b44bffcd4f311133983 else 0) else (if j = 160 then 0x80c0165dd3dd517cf8cd49d37fa4f9df144 else 0)))) else (if j < 200 then (if j < 169 then (if j = 163 then 0xd6f50cb518dbe2c6149be2905ffd464d8f7 else 0) else (if j < 190 then (if j = 169 then 0xdaf8c4190fea52d487f554138ffcec3e395 else 0) else (if j = 190 then 0x83bff4abc13816a437be3af8f891162e395 else 0))) else (if j < 231 then (if j < 204 then (if j = 200 then 0x7dbf8871062f37842f9e40d73367c13c7ff else 0) else (if j = 204 then 0xe2b843f127f351244beb39cfbebd55473ff else 0)) else (if j < 235 then (if j = 231 then 0xe53483a53eea8f94dfff590f0fe13d3a78d else 0) else (if j = 235 then 0xce7bf50cc0f7d69327ec2c572edcd3553ff else 0))))) else (if j < 289 then (if j < 250 then (if j < 245 then (if j = 237 then 0xa4c01660f5e5171f38a046103e8494e6e15 else 0) else (if j < 247 then (if j = 245 then 0xf5b55f6520ef1994ac86f3c9effcb35ad76 else 0) else (if j = 247 then 0x83fff7154d42b2e3bfc741d1a58f9a55f8a else 0))) else (if j < 266 then (if j < 258 then (if j = 250 then 0x7c0016554be856edbca22f55bda0eaf2dcb else 0) else (if j = 258 then 0x7cbff8193342f4a3bb8533da94775e4afe2 else 0)) else (if j < 287 then (if j = 266 then 0xa44015458ae6d08ee0ca594c9f84c7e399b else 0) else (if j = 287 then 0xe4fa8d2130eb9ff58879ffce8f596d38cf4 else 0)))) else (if j < 366 then (if j < 336 then (if j < 325 then (if j = 289 then 0x863ff37fb34192769f9b433736119822fda else 0) else (if j = 325 then 0x867ff3af6c3b55470ba6473a65152a41bc9 else 0)) else (if j < 348 then (if j = 336 then 0xf7bc6ee920f3d7853c90ffcbcf3cd648180 else 0) else (if j = 348 then 0x867f96650b2bf984bfe645d085ebff39783 else 0))) else (if j < 384 then (if j < 371 then (if j = 366 then 0xd73ac52cd5f710f3dbff28532f392a4dbff else 0) else (if j = 371 then 0x7dff64cfbd23d34623c52ffe1485104c3ff else 0)) else (if j < 401 then (if j = 384 then 0xc4b9d598b9e1165407f633d5effced61b61 else 0) else (if j = 401 then 0xd736338cbcf3d4952bff4f978f40cc3ffaf else 0))))))
private def unbiased (j : Nat) : Nat := (if j = 393 then 0x803c7bce2b6ffff43c1553f0e262fe64e7b else 0)

private theorem window0 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 62 orth unbiased (62 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 10 (fun d => checkPair 62 orth unbiased (62 + (336 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 62 pass both released edge tests. -/
theorem checked : Rows 62 63 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row062

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
