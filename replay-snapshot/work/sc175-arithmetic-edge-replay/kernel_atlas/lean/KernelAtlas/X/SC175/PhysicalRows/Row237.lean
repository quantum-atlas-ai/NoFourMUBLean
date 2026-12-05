import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row237

private def orth (j : Nat) : Nat := (if j < 193 then (if j < 71 then (if j < 45 then (if j < 12 then (if j < 7 then (if j = 6 then 0x19fbbfcce1514f8f1d28ffd9841114e44c0 else 0) else (if j = 7 then 0xdf70e5d75e32bff48d411ab924d345731c0 else 0)) else (if j < 38 then (if j = 12 then 0x2dba0ffcfb56cb7e695bede3a4d0fdd2097 else 0) else (if j = 38 then 0xe43298b4b5e7ba5005d94317dd679f6e8c5 else 0))) else (if j < 57 then (if j < 46 then (if j = 45 then 0x6a001597964511fe31454ab924ad34e4952 else 0) else (if j = 46 then 0xd035740f364ebff421862e7533b76287588 else 0)) else (if j < 62 then (if j = 57 then 0x60c015049cf6cdeec5ba51546ebd1cfa0c2 else 0) else (if j < 70 then (if j = 62 then 0x5b40146103e8494e6e15660f5e5171f38a0 else 0) else (if j = 70 then 0x7a8014639e49cebedd814efb148962ec0e0 else 0))))) else (if j < 168 then (if j < 141 then (if j < 118 then (if j = 71 then 0x6140148fca5f89ae59655a78231571f6506 else 0) else (if j = 118 then 0x27388ffd344d0ebe7511d661d610afe20cf else 0)) else (if j < 157 then (if j = 141 then 0xdf70c4f7634ffff21d9b4d3cf34b9962d07 else 0) else (if j = 157 then 0x714015736d445564f39343b1439d728af5a else 0))) else (if j < 178 then (if j < 172 then (if j = 168 then 0x8000155f7d671123f38344f2f461715d7c0 else 0) else (if j = 172 then 0x870185334f53ceaef96e4ffff3bd89c413a else 0)) else (if j < 180 then (if j = 178 then 0xf0f2f63785307ff30d6c3a3d4427c355522 else 0) else (if j < 182 then (if j = 180 then 0xa480136f569a1224e30f643a8429cb31330 else 0) else (if j = 182 then 0x9c0014bb8588d062db6e483ae509692e7ce else 0)))))) else (if j < 292 then (if j < 261 then (if j < 225 then (if j < 224 then (if j = 193 then 0x724015e503e1510df1734fd91df158dacf1 else 0) else (if j = 224 then 0x8f401487796f4db4b7a0493662e9cf5fb6e else 0)) else (if j < 236 then (if j = 225 then 0x16746ffcd75052ded507e856c4f8f1fd0cf else 0) else (if j = 236 then 0xea2b969f6d337f42d97538bff4377a5613f else 0))) else (if j < 267 then (if j < 263 then (if j = 261 then 0x4d06055ceadfcdcd760768d0cce14cffcce else 0) else (if j = 263 then 0x5fc014e8abe70dde91ff4a0dff9145ea128 else 0)) else (if j < 288 then (if j = 267 then 0xd8f69447423d3ff449a82479f483318097d else 0) else (if j < 291 then (if j = 288 then 0x5c805493c64ccf4df17357b4248942ffcfd else 0) else (if j = 291 then 0x7400154538ea4a4e9187651b2cd988ebc4d else 0))))) else (if j < 321 then (if j < 310 then (if j < 304 then (if j = 292 then 0x790013638b5f4aef05b2633c63319fe04c2 else 0) else (if j = 304 then 0x13f76ffd1147952e74e3dfd4d670c1f98f1 else 0)) else (if j < 312 then (if j = 310 then 0xcbf6f71001c6bbe2e6a93956adc73f80501 else 0) else (if j = 312 then 0x4146755ceecf8abd467f6247dd8171ffd28 else 0))) else (if j < 353 then (if j < 322 then (if j = 321 then 0xe5af467351307c63cd9933bff4b73558d6e else 0) else (if j = 322 then 0x68c013638f4d10bf21925ebdf37543df10b else 0)) else (if j < 354 then (if j = 353 then 0xe130d593663dbff38d5e267d33cb4c7298b else 0) else (if j < 406 then (if j = 354 then 0xe038742f79423ff351a23379e3df8b8210b else 0) else (if j = 406 then 0x6fc254dbfa5a8c9d355053b2e4a170ffcec else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 354 then (if j < 322 then (if j = 70 then 0x800018cdb7776277863191d8788eaa6f9a6 else 0) else (if j = 322 then 0x8000161dd198e956c20089d6d94aa775d9c else 0)) else (if j < 373 then (if j = 354 then 0x8000186d589899b7a2a89b99687e067bde7 else 0) else (if j = 373 then 0x8000182a576d5e2ab15d9416784e5598180 else 0))) else (if j < 404 then (if j < 397 then (if j = 385 then 0x800011039aa80809b29a79ddf8826594564 else 0) else (if j = 397 then 0x803ff4f9ecbdddded84c6ca6f58df9686e3 else 0)) else (if j < 407 then (if j = 404 then 0x803ff83d307ec4be5ee4642937bb14784fa else 0) else (if j = 407 then 0x803ff8f29ab09c59245b69191ccdf48658c else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 237 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 237 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 237 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 237 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 237 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 237 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 237 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 237 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 237 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 237 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 237 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 237 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 237 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 237 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 237 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 237 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 237 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 237 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 237 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 237 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 237 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 237 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 237 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 237 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 237 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 237 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 237. -/
theorem checked : Rows 237 238 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row237

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
