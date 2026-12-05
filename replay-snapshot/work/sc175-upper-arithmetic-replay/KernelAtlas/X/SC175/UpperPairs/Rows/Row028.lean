import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row028
private def orth (j : Nat) : Nat := (if j < 217 then (if j < 130 then (if j < 103 then (if j < 60 then (if j < 33 then (if j = 30 then 0x9c80237d44de5534afe6604ecffcf24fb65 else 0) else (if j = 33 then 0xbf87acb0e4ce2785d4ccdf513ffd4e554ce else 0)) else (if j < 96 then (if j = 60 then 0x9c0014c504ec5413f7dc40516e950657be0 else 0) else (if j = 96 then 0x7c80140d1de69594efb258143e14f448fc1 else 0))) else (if j < 116 then (if j < 113 then (if j = 103 then 0x10f053f7b12758c5bbbb433c6498ce4efff else 0) else (if j = 113 then 0x7e8015016c35f7c503c24f4f65bbb442f9f else 0)) else (if j < 125 then (if j = 116 then 0x788015ad2b55b8b323c12119e6c31257fbd else 0) else (if j < 126 then (if j = 125 then 0x898014bce6ead89397d147554ed8af5b7bd else 0) else (if j = 126 then 0x9b401f2523e217f5e893e40daf20d34b5cf else 0))))) else (if j < 181 then (if j < 159 then (if j < 152 then (if j = 130 then 0xb4416f94e7dfa03414afec8d6ffc9568d41 else 0) else (if j = 152 then 0xdb2f1dfff4ed0855bf15976d6c19603fd8 else 0)) else (if j < 161 then (if j = 159 then 0xec773511cae754ce487742d60ffc97fed04 else 0) else (if j = 161 then 0x6c4017016a42f3f347bb4653441b6f55fe8 else 0))) else (if j < 194 then (if j < 183 then (if j = 181 then 0x12ec02c3a14155f6df945235f4c9712dfff else 0) else (if j = 183 then 0xa0001f2cfcdad8858ce3d40fdf2480669d1 else 0)) else (if j < 205 then (if j = 194 then 0x17b6632bff3f17236fee4a7858b8fd187c6 else 0) else (if j < 209 then (if j = 205 then 0xf074a3a5d6e453ef908f5ed08ffc7dfe508 else 0) else (if j = 209 then 0x864014acf556bb6427c8229907ff5f48368 else 0)))))) else (if j < 308 then (if j < 254 then (if j < 221 then (if j < 218 then (if j = 217 then 0x96401eb108de5c04f4d7ed912dbcd457d95 else 0) else (if j = 218 then 0xecf7541db4e2cf5f88e270097ffcbfdcd79 else 0)) else (if j < 240 then (if j = 221 then 0xc7752dfc6379794b7ff50bd9600b9377cf else 0) else (if j = 240 then 0xb7056f112fdb9fa5205dee4c2ffd1c51125 else 0))) else (if j < 272 then (if j < 256 then (if j = 254 then 0x9a80130572e7125527c45c8cee454b49bbf else 0) else (if j = 256 then 0x6f41e7cb3553f6f3ec4fbf23cd0836ff9 else 0)) else (if j < 282 then (if j = 272 then 0xddbd647930e6904ffd1569c7adccdcd9a2a else 0) else (if j < 296 then (if j = 282 then 0x8f001315804cf7f60f854792a84b7f40f23 else 0) else (if j = 296 then 0xadc15e1c9edd633508f0dbd2fffcb66491c else 0))))) else (if j < 335 then (if j < 314 then (if j < 313 then (if j = 308 then 0xd9b6d4c964e7978efc9643d49da4a6ffd9b else 0) else (if j = 313 then 0xa200ef3554e19b65205affcbde313e45166 else 0)) else (if j < 328 then (if j = 314 then 0xf8fab3cdc4f4cccf64d0520c5f54deffd41 else 0) else (if j = 328 then 0xb0839e710ade22e4f078ffcefedd60448e8 else 0))) else (if j < 352 then (if j < 349 then (if j = 335 then 0x788016dd2e54f4f35ba23c57d4e36b6036f else 0) else (if j = 349 then 0x8314353ff2d92b597e73b3dd58d312b3f8 else 0)) else (if j < 361 then (if j = 352 then 0xa90224f916dad6042bd84c113ffcee6174a else 0) else (if j < 387 then (if j = 361 then 0x80c094013fee5334bfa54ed22d2d3d473ff else 0) else (if j = 387 then 0x63c01691123539a47bbe48d503a7df3e3cd else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 387 then (if j < 355 then (if j < 352 then (if j = 308 then 0x8000198daa6ea3f939ab92e2d6421069a42 else 0) else (if j = 352 then 0x80001aae238520d7d11e96e5c5b1e0801fc else 0)) else (if j < 377 then (if j = 355 then 0x80001b92884015db5d60ac65457d8782e0b else 0) else (if j = 377 then 0x800017eead9498b8f53e9264e7c1798d1cd else 0))) else (if j < 405 then (if j < 403 then (if j = 387 then 0x800015c1bb9f24981e088b62f85178915d3 else 0) else (if j = 403 then 0x803ffa53f86719309e1e63533a81b3b2623 else 0)) else (if j < 407 then (if j = 405 then 0x803c96b0efab1f1327ffa5d3e84aa43ba86 else 0) else (if j = 407 then 0x80340a4699725fac4001a85ab87d9fad940 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 28 orth unbiased (28 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 12 (fun d => checkPair 28 orth unbiased (28 + (368 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 28 pass both released edge tests. -/
theorem checked : Rows 28 29 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row028

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
