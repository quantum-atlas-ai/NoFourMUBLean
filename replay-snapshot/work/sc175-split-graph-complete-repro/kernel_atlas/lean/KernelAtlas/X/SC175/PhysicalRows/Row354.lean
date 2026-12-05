import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row354

private def orth (j : Nat) : Nat := (if j < 200 then (if j < 117 then (if j < 59 then (if j < 35 then (if j = 14 then 0x87bfcdc945ffcea628d6e28c2dd1ee54500 else 0) else (if j = 35 then 0x674013b57e3e388497f07a5073f3713eba9 else 0)) else (if j < 75 then (if j = 59 then 0x3f776c5587497ea594f1ffd125aaf24b566 else 0) else (if j = 75 then 0x3c3fff39752d7ea5f8a0f64b1523e12d598 else 0))) else (if j < 144 then (if j < 124 then (if j = 117 then 0x29bc7eed4f3e3ff474e3fdd1f4f3cd2f923 else 0) else (if j = 124 then 0x2dfa6f614144f8e5b8d9db5113e7ff3f18e else 0)) else (if j < 149 then (if j = 144 then 0x90bffd925756cf0da492f40e5678e8d3978 else 0) else (if j = 149 then 0x6440136d775d36b39fe85e5373afda40f88 else 0)))) else (if j < 247 then (if j < 230 then (if j < 210 then (if j = 200 then 0x19395f81134abeb454e2f4146357ff3cd23 else 0) else (if j = 210 then 0x648422f1495877848bff6394c3dfa8357b1 else 0)) else (if j < 237 then (if j = 230 then 0x49c79489424e760413ff791982c3783db66 else 0) else (if j = 237 then 0x203873379e3df8b8210b42f79423ff351a2 else 0))) else (if j < 266 then (if j < 258 then (if j = 247 then 0x2bfe9f85622ffff4c4ceff4a0413f142565 else 0) else (if j = 258 then 0x2e76fcd9504e7f6530feffd4b4772451131 else 0)) else (if j < 344 then (if j = 266 then 0xff842c3a54a7d16ecf64bfff38fb83f539 else 0) else (if j < 384 then (if j = 344 then 0x5345f401753cb624e3ff8615137b7637367 else 0) else (if j = 384 then 0x7cffde2905ffcb25b554f98ece2d7b4d4f3 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 250 then (if j < 149 then (if j < 67 then (if j < 14 then (if j = 2 then 0x80001a25ee729b96da508f53b9e19d6b6c6 else 0) else (if j < 35 then (if j = 14 then 0x8000176a366c23a7de0e655cc7f5ed756e2 else 0) else (if j = 35 then 0x8000189659891768e5af759c99bdb67d646 else 0))) else (if j < 136 then (if j < 78 then (if j = 67 then 0x800018298e989809662d7bd32985ad862b9 else 0) else (if j = 78 then 0x800016563f915cc67a7d61de49b606556cc else 0)) else (if j < 144 then (if j = 136 then 0x800016a9a5952457d2235f98e9c646586dc else 0) else (if j = 144 then 0x800017960b7c67f6adf6589b88ea67612c1 else 0)))) else (if j < 230 then (if j < 169 then (if j < 162 then (if j = 149 then 0x80001a3e16865dc7e56c7f1ba9ad957ee4e else 0) else (if j = 162 then 0x80001562089726367a435d9e793a595d686 else 0)) else (if j < 208 then (if j = 169 then 0x8000163e146ca5c922065f9da7860c7bacf else 0) else (if j = 208 then 0x8000180d657aaaf86de45e5768f67762ad4 else 0))) else (if j < 235 then (if j < 231 then (if j = 230 then 0x800018adcf9e1c796d6c6eda6aadbf76a5b else 0) else (if j = 231 then 0x800015f66869dbe9366a701f373dbb842b4 else 0)) else (if j < 237 then (if j = 235 then 0x800017f9fa586986f6515e1b98420a6daff else 0) else (if j = 237 then 0x800019b99687e067bde786d589899b7a2a8 else 0))))) else (if j < 376 then (if j < 299 then (if j < 266 then (if j = 250 then 0x80001a0588839af87e1b91d659498b7f679 else 0) else (if j < 290 then (if j = 266 then 0x800017e9df919a478a5b7cd3f9a9c0796c0 else 0) else (if j = 290 then 0x8000176644a256ea3d5d67db3ab1ca77a59 else 0))) else (if j < 363 then (if j < 327 then (if j = 299 then 0x803ffb7db338ecae243a8d9926927171260 else 0) else (if j = 327 then 0x803ffbe1dcb41646ad4c6f52e5a2d4802d9 else 0)) else (if j < 365 then (if j = 363 then 0x803ffa8e4c52dc188de26522a8e67345281 else 0) else (if j = 365 then 0x803ffa25be6ce1966a53719196c68678b09 else 0)))) else (if j < 394 then (if j < 382 then (if j < 379 then (if j = 376 then 0x803ff5aa708c2df9dc9f8dd0f8219da4a82 else 0) else (if j = 379 then 0x803f375a050078dc0d954913ca835e28aff else 0)) else (if j < 386 then (if j = 382 then 0x800018856e60afc77e139753a701fe83e9a else 0) else (if j = 386 then 0x803c64615afe1e37e5ba5a9a0ffdd23c235 else 0))) else (if j < 406 then (if j < 400 then (if j = 394 then 0x803ff71f7d5f49091a69232967f61751386 else 0) else (if j = 400 then 0x803d7319c9a6bff7510449e4f387e6769e9 else 0)) else (if j < 407 then (if j = 406 then 0x80001aee56a184a87203a9e6d8e8fe60e31 else 0) else (if j = 407 then 0x803db6a6498395cf44d249d6a4d611ffe2a else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 354 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 354 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 354 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 354 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 354 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 354 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 354 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 354 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 354 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 354 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 354 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 354 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 354 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 354 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 354 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 354 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 354 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 354 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 354 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 354 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 354 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 354 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 354 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 354 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 354 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 354 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 354. -/
theorem checked : Rows 354 355 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row354

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
