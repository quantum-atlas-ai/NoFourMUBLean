import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row162

private def orth (j : Nat) : Nat := (if j < 151 then (if j < 80 then (if j < 22 then (if j < 7 then (if j = 4 then 0x72c014ebb65350442bb6357713f951647da else 0) else (if j = 7 then 0x7dbffdd0a34f9c7e3157f55254d14ee0104 else 0)) else (if j < 72 then (if j = 22 then 0xe3534f7e42abff3d94019bf147bb46e51f else 0) else (if j = 72 then 0x317cb5dbff27d1ee61363cbbe4c4d7f4d75 else 0))) else (if j < 94 then (if j < 83 then (if j = 80 then 0x55c01437b04951346ff0327ce2d17f70376 else 0) else (if j = 83 then 0x81bf66809effd14db1434d5d1dd0e6f24d7 else 0)) else (if j < 104 then (if j = 94 then 0x2b77b583ff3fd02d115d4df4a4c51ffb542 else 0) else (if j < 122 then (if j = 104 then 0x1eb8f52fe43b0def453435fff4394aef914 else 0) else (if j = 122 then 0xff096b3c0447cd1d54149bcd3d7ff4a4f0 else 0))))) else (if j < 259 then (if j < 180 then (if j < 158 then (if j = 151 then 0x2fb914e7ff3292bdd15f4277a5811dfe108 else 0) else (if j = 158 then 0x18f2e733ad2ebc62e94c34bff47fb050520 else 0)) else (if j < 224 then (if j = 180 then 0x7abd562080f64fbd69c950553ddd07ffcf0 else 0) else (if j = 224 then 0x7efff608a3e74d3e19e43d14fed537ee119 else 0))) else (if j < 271 then (if j < 268 then (if j = 259 then 0x16f25657b02dbff3dd0f177f74339760987 else 0) else (if j = 268 then 0x1cf86413ff3b4f3ea974513b043d41f80dc else 0)) else (if j < 275 then (if j = 271 then 0x353795eb7e33529f0950403ff4a130cd175 else 0) else (if j < 359 then (if j = 275 then 0x24ba8733b7267a53b553367ff50b9446938 else 0) else (if j = 359 then 0x3c3845ebff3dd3bc8d323f71e5f509fc56f else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 265 then (if j < 83 then (if j < 33 then (if j < 7 then (if j = 4 then 0x800018bdbd85216811e6701f7a12607259d else 0) else (if j < 22 then (if j = 7 then 0x800018665f8edbe6f1d44e2699b2495fa2c else 0) else (if j = 22 then 0x800019118f9bd7c7965d7d9d7989f172617 else 0))) else (if j < 72 then (if j = 33 then 0x803ff6d62a8de24582657be4178dfc97196 else 0) else (if j < 80 then (if j = 72 then 0x800018498f9626e72dcf705dd99a9463dd9 else 0) else (if j = 80 then 0x80001941fa91de08ed546c9e6a8e586edb2 else 0)))) else (if j < 178 then (if j < 94 then (if j = 83 then 0x800018562c68e60751e970a327de7a5e621 else 0) else (if j < 168 then (if j = 94 then 0x800017b546a323d7d20f679f6a0e7e5b5fe else 0) else (if j = 168 then 0x800018d22660e4c5967270a33796745d63c else 0))) else (if j < 203 then (if j < 180 then (if j = 178 then 0x800015ea197de58722574fe3e97e955ca1d else 0) else (if j = 180 then 0x800016eeaf741ec8a9af67e678527259a0e else 0)) else (if j < 224 then (if j = 203 then 0x800018098f8c64698197775cb9be647e58c else 0) else (if j = 224 then 0x800018ca8a7e1b970dd06fe767c27b58dfd else 0))))) else (if j < 327 then (if j < 296 then (if j < 267 then (if j = 265 then 0x80001a25c092a2a6c591741faa5a4e671b5 else 0) else (if j < 275 then (if j = 267 then 0x8000176a2b951ad6a6514f2459da466123f else 0) else (if j = 275 then 0x8000176db881d9ba3e3d68dbca05ef86618 else 0))) else (if j < 321 then (if j = 296 then 0x803ff4926370f0a5a24592e0e75d7eaa5a9 else 0) else (if j < 324 then (if j = 321 then 0x800016d6ba79d9a7f6135de7d8de485822c else 0) else (if j = 324 then 0x80001836917860d70db269df49366e8e171 else 0)))) else (if j < 379 then (if j < 353 then (if j = 327 then 0x803e29c997613ff37d9552d408bfb68e557 else 0) else (if j < 354 then (if j = 353 then 0x800016f27d94df35e20859664936315f63c else 0) else (if j = 354 then 0x800015d9e793a595d686562089726367a43 else 0))) else (if j < 402 then (if j < 397 then (if j = 379 then 0x803d1691fc2e553ffe54b013a6423ae1cb6 else 0) else (if j = 397 then 0x803ff771d07d62288a1b5220dc9e027c192 else 0)) else (if j < 405 then (if j = 402 then 0x803ffa43e2440bd7c1d11f3c194db43c6ca else 0) else (if j = 405 then 0x803ffa3112a75417ca9359ab47d2e37413e else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 162 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 162 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 162 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 162 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 162 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 162 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 162 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 162 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 162 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 162 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 162 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 162 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 162 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 162 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 162 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 162 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 162 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 162 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 162 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 162 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 162 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 162 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 162 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 162 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 162 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 162 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 162. -/
theorem checked : Rows 162 163 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row162

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
