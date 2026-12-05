import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row006
private def orth (j : Nat) : Nat := (if j < 223 then (if j < 142 then (if j < 77 then (if j < 43 then (if j < 35 then (if j = 16 then 0x7ffff2bf9348755705885d7994239445141 else 0) else (if j = 35 then 0xba037f34e5ffd2c4d4eeef914dee1055c4b else 0)) else (if j < 67 then (if j = 43 then 0x7d7ef21fd344f5c7795b4cf8e357ff3b17f else 0) else (if j = 67 then 0xeeb53ffd524290ce74fce18ea42d7afe512 else 0))) else (if j < 97 then (if j < 84 then (if j = 77 then 0xdcb76f54b6517b850137ffd3f4637c4f4f0 else 0) else (if j = 84 then 0x827ff3ed688433b44b404c19848faf48b45 else 0)) else (if j < 109 then (if j = 97 then 0xc5382fcd204234763d0ecbd2d4cbff3d97c else 0) else (if j < 128 then (if j = 109 then 0x833ff0bbe344f97789624b7ed36fe64690b else 0) else (if j = 128 then 0x767ff23d666db685d7784a935597b6343b6 else 0))))) else (if j < 160 then (if j < 149 then (if j < 147 then (if j = 142 then 0x4088427fb9d70017aa6176f6de4d693dcc6 else 0) else (if j = 147 then 0x73bff39da642f446d36f8591e58af73af88 else 0)) else (if j < 155 then (if j = 149 then 0x9943fe450bef4d953d80ffd03de95a550d6 else 0) else (if j = 155 then 0xd736bffd144076653539e01364eff042d14 else 0))) else (if j < 190 then (if j < 177 then (if j = 160 then 0xfff38fdcb24a918fa12df38994ea03eacb1 else 0) else (if j = 177 then 0xddf5dffce24b38e47d45eb50739bdd56530 else 0)) else (if j < 191 then (if j = 190 then 0x803ff2a7843136e8598b49b8848bf442932 else 0) else (if j < 210 then (if j = 191 then 0xcc38ff35353ffb1594e9ffcfa5e76f3d92a else 0) else (if j = 210 then 0xa1801f946af1d354699af5172e4d6758060 else 0)))))) else (if j < 290 then (if j < 250 then (if j < 230 then (if j < 229 then (if j = 223 then 0x4248c4f76fb9c016d6b680f02e35643d915 else 0) else (if j = 229 then 0x827ff3f1515ef75437b67b59530f7440347 else 0)) else (if j < 237 then (if j = 230 then 0x82801f60aeeb4e5525a0f5143f29443e8e0 else 0) else (if j = 237 then 0xe67bbffd9841114e44c0fcce1514f8f1d28 else 0))) else (if j < 266 then (if j < 251 then (if j = 250 then 0xf2f24fb9863d8bef4d06ffce74d920fb4d7 else 0) else (if j = 251 then 0x7e3ff269246f7884bbd04f1833c3ff3178e else 0)) else (if j < 279 then (if j = 266 then 0xf1bacffcf241d45f2cf8e2c87529daef90d else 0) else (if j < 289 then (if j = 279 then 0xe033cffcdb5134c46d7cd71653cbe65a8fd else 0) else (if j = 289 then 0x7c7ff3afb944b385f19675b4b44b7c2d99b else 0))))) else (if j < 337 then (if j < 302 then (if j < 299 then (if j = 290 then 0x9c401f64eaf550b5bcefe8534e89f73c0a2 else 0) else (if j = 299 then 0x76bff343b7297687e173557514a7f228d9e else 0)) else (if j < 306 then (if j = 302 then 0x823ff47d9b4635951f8f931543f70d46b3c else 0) else (if j < 325 then (if j = 306 then 0x4cc9d0077ff2cf58d18c6c797cc57c490e6 else 0) else (if j = 325 then 0x887ff1f7e34b3735ed866cb8f327c936d51 else 0)))) else (if j < 358 then (if j < 344 then (if j = 337 then 0xca33ef80f4537265e141bed6f417ff4b964 else 0) else (if j = 344 then 0x9fc01ee4d0ec9435a917e196adc5d64ec8e else 0)) else (if j < 390 then (if j = 358 then 0xc77c4ffd3d3937c5c4f2e710e61fcf2e946 else 0) else (if j < 394 then (if j = 390 then 0x87c01f4519fa8994916ef40dafb14747905 else 0) else (if j = 394 then 0xd4fb4ffd3a45b9545506e9cc3473f148569 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 327 then (if j = 155 then 0x8000167a327b1f3866398ae3f9855f7e1dd else 0) else (if j < 371 then (if j = 327 then 0x803ff9862284a213be5b999b3ca9b45d195 else 0) else (if j = 371 then 0x800019ae43949713fe909ed93a25746ee3a else 0))) else (if j < 392 then (if j = 385 then 0x800015bf05a24fc6766a8924e9965d52183 else 0) else (if j < 401 then (if j = 392 then 0x803ff939af6c4cd677e8b9ec4541f9b2443 else 0) else (if j = 401 then 0x803ff25480da1789c79aa211cace5e242bb else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 6 orth unbiased (6 + (384 + d))) = true :=
  by decide +kernel

private theorem window400 : allNat 2 (fun d => checkPair 6 orth unbiased (6 + (400 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 6 pass both released edge tests. -/
theorem checked : Rows 6 7 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window400
end Row006

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
