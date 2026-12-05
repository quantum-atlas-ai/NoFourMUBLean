import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row322

private def orth (j : Nat) : Nat := (if j < 177 then (if j < 77 then (if j < 58 then (if j < 2 then (if j = 0 then 0xf30e5d0b8fc4b1e7d9454175e110fffca9 else 0) else (if j < 14 then (if j = 2 then 0x8180159bca3751be8d352e3c051548ec14b else 0) else (if j = 14 then 0xe379b433d63f4fc49bff32b9a2256d84395 else 0))) else (if j < 67 then (if j < 59 then (if j = 58 then 0xeef684efdc5a50b2efbb2bbcf46113567ff else 0) else (if j = 59 then 0x66001de48a5c595e8556f391240570efcef else 0)) else (if j < 75 then (if j = 67 then 0x84818553f049d02db1263f36046d42ffd48 else 0) else (if j = 75 then 0x5e801dd50957dcae2ccfcd93a640edf3945 else 0)))) else (if j < 147 then (if j < 97 then (if j < 84 then (if j = 77 then 0x8a00151f923bfe34992f153924bf777619c else 0) else (if j = 84 then 0xe7cd6d480ffccdfe1071c9d3f8902faced else 0)) else (if j < 117 then (if j = 97 then 0xb3c3979b943f3d826d18407ff393d63ed4b else 0) else (if j = 117 then 0x76001ea4fa5713be313adc1cc5b4f3e24db else 0))) else (if j < 160 then (if j < 155 then (if j = 147 then 0xead2654eedf477dce1654511d5d5fffce9 else 0) else (if j = 155 then 0x968016ebb831fc136d2c2dbcb4a3be58937 else 0)) else (if j < 169 then (if j = 160 then 0x7e001527cf4bcebdd95841f8646184ee51f else 0) else (if j = 169 then 0xf8bc537bff5a4f03f3cd3cbe22bd4d59bca else 0))))) else (if j < 250 then (if j < 229 then (if j < 191 then (if j = 177 then 0x8e8055dbb93afff37d0717fc53dfb57096e else 0) else (if j < 204 then (if j = 191 then 0x9f00173bb71fbfe458ea05ffa53b7d589c1 else 0) else (if j = 204 then 0xee3484bfc6554eb33bfd253ff31d6a5ffbd else 0))) else (if j < 235 then (if j < 231 then (if j = 229 then 0x1032f60c5bffcfeee56c38d64fc0d9f6d15 else 0) else (if j = 231 then 0xfd7432dbe56e4b6427ec427ff1c98f527ae else 0)) else (if j < 237 then (if j = 235 then 0xd83ec59fdc26925427f623b3e3c90e8d7ff else 0) else (if j = 237 then 0x974015ebdf37543df10b3638f4d10bf2192 else 0)))) else (if j < 337 then (if j < 279 then (if j < 266 then (if j = 250 then 0x700205e3fc41127d3115327375c52effd62 else 0) else (if j = 266 then 0x9a8014bfc6450fcecd49427da39957e9d39 else 0)) else (if j < 302 then (if j = 279 then 0x83801507a946fc73755832b90427ae77114 else 0) else (if j = 302 then 0x9eed5d086eccd1e29f7404e6f6509ffd39 else 0))) else (if j < 366 then (if j < 358 then (if j = 337 then 0xa441e6d3a84e7d11e123533b6317ff48d16 else 0) else (if j = 358 then 0xb00367fb8e2779c3f53d337ff5037243d73 else 0)) else (if j < 388 then (if j = 366 then 0xdf799553ca40cd6427ff20f7435162783f3 else 0) else (if j = 388 then 0xa10065c3aa3c128f1909317ff44536dd182 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 266 then (if j < 237 then (if j < 204 then (if j < 160 then (if j = 155 then 0x8000176dc9791e89523c5e1c6995fa8a63a else 0) else (if j = 160 then 0x8000189d91935de67a7f64dd596e566b23a else 0)) else (if j < 231 then (if j = 204 then 0x800018b62f6f5d6915cc66dd19565e831d5 else 0) else (if j = 231 then 0x8000176a158d9c6a7177705b49563d8a9cf else 0))) else (if j < 255 then (if j < 251 then (if j = 237 then 0x8000189d6d94aa775d9c61dd198e956c200 else 0) else (if j = 251 then 0x80001939875ceb16367a72dd874e4d6fa7f else 0)) else (if j < 258 then (if j = 255 then 0x803ff7955f3b6e6b26204f678816f374981 else 0) else (if j = 258 then 0x800017b9e5a35d05f2554e20f99e506ea49 else 0)))) else (if j < 358 then (if j < 339 then (if j < 333 then (if j = 266 then 0x800016c1df99e426762b621bb9ce6872a18 else 0) else (if j = 333 then 0x803ffe8ddb639ee850f2a06a93aea79c8d3 else 0)) else (if j < 348 then (if j = 339 then 0x800019568a74dd45821a776576ea5e6262a else 0) else (if j = 348 then 0x800015ea106b2af6be6b6260287a866a628 else 0))) else (if j < 385 then (if j < 379 then (if j = 358 then 0x800016be2469dafb65fe60d999b5ed99625 else 0) else (if j = 379 then 0x803c47fe752820affce23416fb7d3fd963e else 0)) else (if j < 391 then (if j = 385 then 0x800014db4274865a66b88ce205ed6f9626c else 0) else (if j < 398 then (if j = 391 then 0x803f5b7bc90065b471e01bbe99099a3cedb else 0) else (if j = 398 then 0x803ffcb4fb7e60eb3d024ea7a6fb1e709ae else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 322 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 322 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 322 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 322 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 322 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 322 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 322 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 322 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 322 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 322 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 322 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 322 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 322 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 322 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 322 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 322 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 322 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 322 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 322 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 322 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 322 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 322 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 322 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 322 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 322 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 322 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 322. -/
theorem checked : Rows 322 323 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row322

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
