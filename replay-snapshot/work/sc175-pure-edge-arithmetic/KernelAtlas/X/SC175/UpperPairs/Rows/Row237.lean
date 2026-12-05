import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row237
private def orth (j : Nat) : Nat := (if j < 310 then (if j < 288 then (if j < 263 then (if j = 261 then 0x4d06055ceadfcdcd760768d0cce14cffcce else 0) else (if j < 267 then (if j = 263 then 0x5fc014e8abe70dde91ff4a0dff9145ea128 else 0) else (if j = 267 then 0xd8f69447423d3ff449a82479f483318097d else 0))) else (if j < 292 then (if j < 291 then (if j = 288 then 0x5c805493c64ccf4df17357b4248942ffcfd else 0) else (if j = 291 then 0x7400154538ea4a4e9187651b2cd988ebc4d else 0)) else (if j < 304 then (if j = 292 then 0x790013638b5f4aef05b2633c63319fe04c2 else 0) else (if j = 304 then 0x13f76ffd1147952e74e3dfd4d670c1f98f1 else 0)))) else (if j < 322 then (if j < 312 then (if j = 310 then 0xcbf6f71001c6bbe2e6a93956adc73f80501 else 0) else (if j < 321 then (if j = 312 then 0x4146755ceecf8abd467f6247dd8171ffd28 else 0) else (if j = 321 then 0xe5af467351307c63cd9933bff4b73558d6e else 0))) else (if j < 354 then (if j < 353 then (if j = 322 then 0x68c013638f4d10bf21925ebdf37543df10b else 0) else (if j = 353 then 0xe130d593663dbff38d5e267d33cb4c7298b else 0)) else (if j < 406 then (if j = 354 then 0xe038742f79423ff351a23379e3df8b8210b else 0) else (if j = 406 then 0x6fc254dbfa5a8c9d355053b2e4a170ffcec else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 354 then (if j = 322 then 0x8000161dd198e956c20089d6d94aa775d9c else 0) else (if j < 373 then (if j = 354 then 0x8000186d589899b7a2a89b99687e067bde7 else 0) else (if j = 373 then 0x8000182a576d5e2ab15d9416784e5598180 else 0))) else (if j < 404 then (if j < 397 then (if j = 385 then 0x800011039aa80809b29a79ddf8826594564 else 0) else (if j = 397 then 0x803ff4f9ecbdddded84c6ca6f58df9686e3 else 0)) else (if j < 407 then (if j = 404 then 0x803ff83d307ec4be5ee4642937bb14784fa else 0) else (if j = 407 then 0x803ff8f29ab09c59245b69191ccdf48658c else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 237 orth unbiased (237 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 237 orth unbiased (237 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 237 orth unbiased (237 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 237 orth unbiased (237 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 237 orth unbiased (237 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 237 orth unbiased (237 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 237 orth unbiased (237 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 237 orth unbiased (237 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 237 orth unbiased (237 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 237 orth unbiased (237 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 11 (fun d => checkPair 237 orth unbiased (237 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 237 pass both released edge tests. -/
theorem checked : Rows 237 238 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row237

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
