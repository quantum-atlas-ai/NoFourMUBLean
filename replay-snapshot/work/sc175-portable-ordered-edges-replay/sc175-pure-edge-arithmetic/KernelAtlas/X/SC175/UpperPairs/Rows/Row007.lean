import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row007
private def orth (j : Nat) : Nat := (if j < 204 then (if j < 117 then (if j < 67 then (if j < 58 then (if j < 31 then (if j = 14 then 0x783fff9d18e88fd4195cf80fef296350cb2 else 0) else (if j = 31 then 0x7fffff309d5055fead4dd2c8f4c640e8d12 else 0)) else (if j < 59 then (if j = 58 then 0x6fffff84f4e655244d2cebd54dedb85e051 else 0) else (if j = 59 then 0x25753f9d1252f8a4d8fcffd1156f6c4f8ec else 0))) else (if j < 78 then (if j < 75 then (if j = 67 then 0x7b7313bff41b9062d926a7d422ff833134 else 0) else (if j = 75 then 0x3775bffd3e47f2d5d902d4d0b56fd244d62 else 0)) else (if j < 99 then (if j = 78 then 0x7dbfcffd003fd33f2106ea45550e16eb0fe else 0) else (if j = 99 then 0x80ffff7d044514ff00faf444c609ddd8523 else 0)))) else (if j < 160 then (if j < 136 then (if j < 124 then (if j = 117 then 0x2a72effd10543384d535de57956fc6490c8 else 0) else (if j = 124 then 0x2ef24ffd105bf0951135c695243beb5414b else 0)) else (if j < 144 then (if j = 136 then 0x77bffff1194b108e9912ee4c9401acf4102 else 0) else (if j = 144 then 0x887fffed8e3852ceecaff94675896eea53b else 0))) else (if j < 169 then (if j < 162 then (if j = 160 then 0x97ac0878658b7f645e765bdd26fff58093 else 0) else (if j = 162 then 0x82bfff55254d14ee0104dd0a34f9c7e3157 else 0)) else (if j < 200 then (if j = 169 then 0x727fffbd10d55214e553e8547edd6b424ed else 0) else (if j = 200 then 0x24ef5ffce66472746949d159944fd4560e4 else 0))))) else (if j < 258 then (if j < 231 then (if j < 210 then (if j < 208 then (if j = 204 then 0x713fffad13f194b45cd9efd10e0a145803b else 0) else (if j = 208 then 0x81bfffd968374dff5910ff0d05112bfd0d1 else 0)) else (if j < 230 then (if j = 210 then 0x8f00800573837705cf9d40d0f577ed2abfa else 0) else (if j = 230 then 0x6a801281797834f4c3885e17f40fb935777 else 0))) else (if j < 237 then (if j < 235 then (if j = 231 then 0x793fff9932e7548508c1d4d32eca16438a5 else 0) else (if j = 235 then 0x6cbf5f5cbddf12a3a5ddffd50e6d196087b else 0)) else (if j < 247 then (if j = 237 then 0x20f0e1ab924d345731c05d75e32bff48d41 else 0) else (if j = 247 then 0x2eb46ffd374fb374593fdd0fd493d359932 else 0)))) else (if j < 348 then (if j < 290 then (if j < 266 then (if j = 258 then 0x19334ffcdc5cf884351df455644fa2574c8 else 0) else (if j = 266 then 0xe313007b85c77a651c964fe326fdd544c0 else 0)) else (if j < 344 then (if j = 290 then 0x6f401289d15df24637657654052b5c3576b else 0) else (if j = 344 then 0x79c01059b460f7665fa6628fc557c325fca else 0))) else (if j < 384 then (if j < 366 then (if j = 348 then 0x36b1dff5254bf0e58140bd95852bff4754c else 0) else (if j = 366 then 0x6d7ffff0d5ee1063bd81fbd2ae91a556c42 else 0)) else (if j < 388 then (if j = 384 then 0x6efdcf40e4e1cef429ccffd28ee512510ca else 0) else (if j = 388 then 0x1e70306f9b5b762751a7463cf2e7ff5f4e4 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j = 162 then 0x800014e2699b2495fa2c8665f8edbe6f1d4 else 0) else (if j < 407 then (if j = 365 then 0x803ff865d53e6d656ee89954f6f1cb75aee else 0) else (if j = 407 then 0x803945de7e891a3ffc45669be511ede89d5 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 7 orth unbiased (7 + (384 + d))) = true :=
  by decide +kernel

private theorem window400 : allNat 1 (fun d => checkPair 7 orth unbiased (7 + (400 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 7 pass both released edge tests. -/
theorem checked : Rows 7 8 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 1)] (by decide +kernel)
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
end Row007

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
