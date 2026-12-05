import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row240

private def orth (j : Nat) : Nat := (if j < 129 then (if j < 48 then (if j < 34 then (if j < 20 then (if j < 10 then (if j = 3 then 0x65c01ee4c7fdce84c96ffd110ef9574f0ab else 0) else (if j = 10 then 0x7dbff12bab46b867d17648fe1437ad4f505 else 0)) else (if j < 28 then (if j = 20 then 0x2af7af74fa477aa54511ffcf24ff894b11b else 0) else (if j = 28 then 0x49056ee4c2ffd1c51125f112fdb9fa5205d else 0))) else (if j < 37 then (if j < 36 then (if j = 34 then 0x7e3ba2a3583af389099b3bf3e4d7ff4d16a else 0) else (if j = 36 then 0xbd0804eb69bac016b6c486f2be095d388fb else 0)) else (if j < 39 then (if j = 37 then 0x80fff183ba4735d81d663aba93affd4995f else 0) else (if j = 39 then 0x2f3acf7133397ab58102ffd136538c360f7 else 0)))) else (if j < 81 then (if j < 66 then (if j < 52 then (if j = 48 then 0x84fff3c5ac3bb685afa38f1074eb143d37b else 0) else (if j = 52 then 0x5cc01f6493fe5285511ee9961e79cd46474 else 0)) else (if j < 74 then (if j = 66 then 0xa00114f730ae80185ac28aee2de19e410da else 0) else (if j = 74 then 0x1ffd6ffd8e40937db0ceeecd051130ebd52 else 0))) else (if j < 101 then (if j < 98 then (if j = 81 then 0x17384ffdcb38cefe60ccf50f54b4e4ff929 else 0) else (if j = 98 then 0x7b3ff391725e76a417c26d98138bb43d33f else 0)) else (if j < 121 then (if j = 101 then 0x30b61fd1223f7495b138d193450fff44533 else 0) else (if j = 121 then 0x863ff34b7941f327c18c4ff614aba741d89 else 0))))) else (if j < 249 then (if j < 148 then (if j < 137 then (if j < 133 then (if j = 129 then 0x8e7ff3c98836b515cbea89d8043b4329363 else 0) else (if j = 133 then 0x13fa5ffda11d13af90cef745c6d947f1106 else 0)) else (if j < 140 then (if j = 137 then 0x10374ffd2e3c53dea4fddd8944e9d4f3d1a else 0) else (if j = 140 then 0x2df7fffd3a37b5054149d74d04b7f951d67 else 0))) else (if j < 227 then (if j < 207 then (if j = 148 then 0xc332f7d6b3d8c5f1d34ffcdd54943f3cc0 else 0) else (if j = 207 then 0x62831e8921ffcdb55d0dea4f1eadbb4acd5 else 0)) else (if j < 242 then (if j = 227 then 0x24b8fffcef45f6650952e5d1244bdb5411b else 0) else (if j = 242 then 0x3cb9affd592ef62664f2d6cf65c7fc35d6c else 0)))) else (if j < 320 then (if j < 285 then (if j < 257 then (if j = 249 then 0x17f40ec96e404e2e097ad9d464ed37ffce2 else 0) else (if j = 257 then 0x81bff2d9805c3844bbaa651154b39b3d39c else 0)) else (if j < 300 then (if j = 285 then 0x783ff1f3b7443746cd9562b813ffcf39542 else 0) else (if j = 300 then 0x883ff3c755227628f594447495b7da3c16f else 0))) else (if j < 356 then (if j < 327 then (if j = 320 then 0x723ff2875d4ff546b9c1617694879a50915 else 0) else (if j = 327 then 0x62844eed19f80a13e9b1ffccbe1557578fc else 0)) else (if j < 372 then (if j = 356 then 0x61c01e9913fd110628b8e5d20e3601408b8 else 0) else (if j = 372 then 0x8b7ff239434fb96597f654d4f483f027fae else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 376 then (if j = 372 then 0x80001a61b44da3b84a3097a0c9856a851b6 else 0) else (if j < 406 then (if j = 376 then 0x80001951629bddd9fd809b1ac9b15689202 else 0) else (if j = 406 then 0x8039a6c989ffc5a9f5ef54a16dce234d9cc else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 240 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 240 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 240 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 240 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 240 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 240 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 240 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 240 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 240 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 240 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 240 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 240 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 240 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 240 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 240 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 240 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 240 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 240 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 240 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 240 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 240 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 240 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 240 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 240 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 240 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 240 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 240. -/
theorem checked : Rows 240 241 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row240

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
