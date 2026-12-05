import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row057

private def orth (j : Nat) : Nat := (if j < 200 then (if j < 109 then (if j < 27 then (if j < 16 then (if j < 14 then (if j = 2 then 0x89c01521a3e64e7e250c534c6e7547e756c else 0) else (if j = 14 then 0xe43874a557ffcf73a3a24d0c5fa50e523c7 else 0)) else (if j < 25 then (if j = 16 then 0x7cbff50b713814b6d76d3e77b561834539d else 0) else (if j = 25 then 0xf0783f90d5ffd403393aef0f9e1079595e8 else 0))) else (if j < 59 then (if j < 58 then (if j = 27 then 0x3cc565fab2433b9c2c013ece88832de3d43 else 0) else (if j = 58 then 0xd93414b17ffb11046f3f5910fca14a473ff else 0)) else (if j < 67 then (if j = 59 then 0x813ff60da63c3b537f52271816ff384afc2 else 0) else (if j < 75 then (if j = 67 then 0x84c01499d1eeceaf3c954a4d1fb4faf8d3c else 0) else (if j = 75 then 0x8cfff4d1bb2b7ba4e7723f8fa7eb8b4277a else 0))))) else (if j < 160 then (if j < 124 then (if j < 117 then (if j = 109 then 0x793ff55b5a3155a67794457d15751155757 else 0) else (if j = 117 then 0x877ef6817b1fbe93d78a30d3f6278f3a3ff else 0)) else (if j < 150 then (if j = 124 then 0x8a7ff759981d7954377a574d743bcd3fff2 else 0) else (if j = 150 then 0xffefcf8149fccf3464d9ff8a8dd4e240203 else 0))) else (if j < 169 then (if j < 163 then (if j = 160 then 0x7a01e5a220db4d9d0cef55110ffd35df0ec else 0) else (if j = 163 then 0xedf49e8920f099045cd4f18c5ffcfa50d39 else 0)) else (if j < 190 then (if j = 169 then 0xe7b8342d70ffccd46b9e638e4fd0f33c3b8 else 0) else (if j < 195 then (if j = 190 then 0x823ff593743d1854c37f3ef6382d3b4474b else 0) else (if j = 195 then 0x4103e8aa1d0079cf105935cc070787e2d96 else 0)))))) else (if j < 273 then (if j < 237 then (if j < 231 then (if j < 204 then (if j = 200 then 0x7ffd18097426ba33cb5b479423ff9b423ff else 0) else (if j = 204 then 0xe2b514b574ffcdc48364524bcda9774abf0 else 0)) else (if j < 235 then (if j = 231 then 0xef33c3b98bffc9a503ad658a4fad3f3afb1 else 0) else (if j = 235 then 0xcef8f59d24ff5373337641d3cd9105557ff else 0))) else (if j < 247 then (if j < 245 then (if j = 237 then 0x9f40151546ebd1cfa0c25049cf6cdeec5ba else 0) else (if j = 245 then 0xfa706ffd48f350031526ee487e28a064a04 else 0)) else (if j < 250 then (if j = 247 then 0x877ff731aa30f7a30f8a440ea5af90527c3 else 0) else (if j < 266 then (if j = 250 then 0x7500156592ef50be58b738d20e511ff5973 else 0) else (if j = 266 then 0x9bc1b475d9e38d9ed0ef6488cffd11e3944 else 0))))) else (if j < 336 then (if j < 287 then (if j < 274 then (if j = 273 then 0x340e46265f36fc8dd401400da76f5ce455e else 0) else (if j = 274 then 0x3d4a5879c4007acf5c9a3b4c767789e15a1 else 0)) else (if j < 289 then (if j = 287 then 0xf0b6ae316df053b484ebffcc4dd13b45578 else 0) else (if j < 333 then (if j = 289 then 0x853ff423544ad5177f494f31b5a1cd3a38c else 0) else (if j = 333 then 0xe76f4e5945ed994410d7ffce8dbd4148148 else 0)))) else (if j < 366 then (if j < 348 then (if j = 336 then 0xfff70fd560f28b541d25fa4a4d08b55362f else 0) else (if j = 348 then 0x8b3ff6dd5914fce437c2468ea5e3e1367c8 else 0)) else (if j < 384 then (if j = 366 then 0xd3f7b59524ff0e645b7f3bd15dc54b507ff else 0) else (if j < 388 then (if j = 384 then 0xd0bbb5b4eefc50e383c639519ffcea5cba7 else 0) else (if j = 388 then 0xb40014ad4ff00d0f990f5dc33f651ae11df else 0)))))))
private def unbiased (j : Nat) : Nat := (if j = 250 then 0x80001ac99a542338c2018f5997a2687460a else 0)

private theorem window0 : allNat 16 (fun d => checkPair 57 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 57 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 57 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 57 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 57 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 57 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 57 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 57 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 57 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 57 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 57 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 57 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 57 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 57 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 57 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 57 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 57 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 57 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 57 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 57 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 57 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 57 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 57 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 57 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 57 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 57 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 57. -/
theorem checked : Rows 57 58 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row057

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
