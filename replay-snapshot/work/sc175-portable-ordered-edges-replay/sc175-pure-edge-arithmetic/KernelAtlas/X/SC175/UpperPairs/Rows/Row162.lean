import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row162
private def orth (j : Nat) : Nat := (if j < 268 then (if j < 224 then (if j = 180 then 0x7abd562080f64fbd69c950553ddd07ffcf0 else 0) else (if j < 259 then (if j = 224 then 0x7efff608a3e74d3e19e43d14fed537ee119 else 0) else (if j = 259 then 0x16f25657b02dbff3dd0f177f74339760987 else 0))) else (if j < 275 then (if j < 271 then (if j = 268 then 0x1cf86413ff3b4f3ea974513b043d41f80dc else 0) else (if j = 271 then 0x353795eb7e33529f0950403ff4a130cd175 else 0)) else (if j < 359 then (if j = 275 then 0x24ba8733b7267a53b553367ff50b9446938 else 0) else (if j = 359 then 0x3c3845ebff3dd3bc8d323f71e5f509fc56f else 0))))
private def unbiased (j : Nat) : Nat := (if j < 321 then (if j < 224 then (if j < 180 then (if j < 178 then (if j = 168 then 0x800018d22660e4c5967270a33796745d63c else 0) else (if j = 178 then 0x800015ea197de58722574fe3e97e955ca1d else 0)) else (if j < 203 then (if j = 180 then 0x800016eeaf741ec8a9af67e678527259a0e else 0) else (if j = 203 then 0x800018098f8c64698197775cb9be647e58c else 0))) else (if j < 267 then (if j < 265 then (if j = 224 then 0x800018ca8a7e1b970dd06fe767c27b58dfd else 0) else (if j = 265 then 0x80001a25c092a2a6c591741faa5a4e671b5 else 0)) else (if j < 275 then (if j = 267 then 0x8000176a2b951ad6a6514f2459da466123f else 0) else (if j < 296 then (if j = 275 then 0x8000176db881d9ba3e3d68dbca05ef86618 else 0) else (if j = 296 then 0x803ff4926370f0a5a24592e0e75d7eaa5a9 else 0))))) else (if j < 354 then (if j < 327 then (if j < 324 then (if j = 321 then 0x800016d6ba79d9a7f6135de7d8de485822c else 0) else (if j = 324 then 0x80001836917860d70db269df49366e8e171 else 0)) else (if j < 353 then (if j = 327 then 0x803e29c997613ff37d9552d408bfb68e557 else 0) else (if j = 353 then 0x800016f27d94df35e20859664936315f63c else 0))) else (if j < 397 then (if j < 379 then (if j = 354 then 0x800015d9e793a595d686562089726367a43 else 0) else (if j = 379 then 0x803d1691fc2e553ffe54b013a6423ae1cb6 else 0)) else (if j < 402 then (if j = 397 then 0x803ff771d07d62288a1b5220dc9e027c192 else 0) else (if j < 405 then (if j = 402 then 0x803ffa43e2440bd7c1d11f3c194db43c6ca else 0) else (if j = 405 then 0x803ffa3112a75417ca9359ab47d2e37413e else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 162 orth unbiased (162 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 6 (fun d => checkPair 162 orth unbiased (162 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 162 pass both released edge tests. -/
theorem checked : Rows 162 163 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row162

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
