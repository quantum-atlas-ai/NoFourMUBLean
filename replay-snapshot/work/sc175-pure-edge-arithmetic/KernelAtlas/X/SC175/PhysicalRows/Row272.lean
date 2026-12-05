import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row272

private def orth (j : Nat) : Nat := (if j < 173 then (if j < 73 then (if j < 50 then (if j < 28 then (if j = 3 then 0x97a767801fb951d7dc245d4dff489fc524 else 0) else (if j < 48 then (if j = 28 then 0x22bd669c7adccdcd9a2a47930e6904ffd15 else 0) else (if j = 48 then 0x863fc30be8668ec44bbd517ff24952477bb else 0))) else (if j < 52 then (if j = 50 then 0x3ab6d463ff50517c557d5bb5b3bd45f4133 else 0) else (if j < 61 then (if j = 52 then 0x16b5b61447f9505d9de358d71e34c4ffcdc else 0) else (if j = 61 then 0x7bbe655fcd3e3e3430f42dbff43bb648d64 else 0)))) else (if j < 108 then (if j < 87 then (if j = 73 then 0x2ef2b4d3ff41d74c294852b315190ef7953 else 0) else (if j < 98 then (if j = 87 then 0x64801ee88f7098dbd174e09a05e933e14ac else 0) else (if j = 98 then 0x89fff38be42fd2c64bbc6176d0e14c85377 else 0))) else (if j < 143 then (if j < 129 then (if j = 108 then 0x6fbff46be32abd45ed0a0afaa667726957b else 0) else (if j = 129 then 0x8ffff37fcf61cf4543865c3b02c573447ab else 0)) else (if j < 146 then (if j = 143 then 0x70fff547ee2bfbd4e91c27fdb593b050133 else 0) else (if j = 146 then 0x7d7ff31be5457f24a52524bd13fbb66f52d else 0))))) else (if j < 255 then (if j < 232 then (if j < 216 then (if j = 173 then 0x7ac1af40016c9bed3172f1d5741153f74ae else 0) else (if j < 219 then (if j = 216 then 0x8abff3e7e2430d759bdc4bbcd0e1906db87 else 0) else (if j = 219 then 0x7d3ff2a3d341bed6190c0b3824ef8e86d6f else 0))) else (if j < 244 then (if j < 241 then (if j = 232 then 0x2d77447bff4053dd3159513c73a91ee3560 else 0) else (if j = 241 then 0x753ff4c3fb2e3f053cde0b3d8527a06a569 else 0)) else (if j < 246 then (if j = 244 then 0x29b5847bff39d79c85624735c5ed23f012a else 0) else (if j = 246 then 0x823ff33bd349bba53532317734d3c269d2b else 0)))) else (if j < 293 then (if j < 257 then (if j = 255 then 0x85bff53ff43cbd23cd06403ae45ffc4c50e else 0) else (if j < 262 then (if j = 257 then 0x813ff39bfa46d154c3c0503ad2591c66bc7 else 0) else (if j = 262 then 0x3b3474bfff4d95db25765a2dc5893efc12c else 0))) else (if j < 343 then (if j < 317 then (if j = 293 then 0x39b7d3dfff4c126c619c56b544cd6af04f4 else 0) else (if j = 317 then 0x8d3ff2c3d3634fb553a1633d51118b5936c else 0)) else (if j < 372 then (if j = 343 then 0x8a801e3c546ae01cb544eb91046167fc4d3 else 0) else (if j = 372 then 0x83bff487d940d3351f895375a3e912637c1 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 372 then (if j < 327 then (if j = 317 then 0x80001899ebb35e5954e67ea199c2335d9d4 else 0) else (if j < 365 then (if j = 327 then 0x80001bae9e6ea3e335b3972a65827b4dded else 0) else (if j = 365 then 0x800018e65224ed258eae89e6162e674da50 else 0))) else (if j < 379 then (if j = 372 then 0x800019953e57aab846438f2138225f6a1a2 else 0) else (if j < 401 then (if j = 379 then 0x800017c36300a2fded006463b8ee367b1d7 else 0) else (if j = 401 then 0x803717d801c423f93a6d74aea63db85ae93 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 272 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 272 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 272 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 272 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 272 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 272 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 272 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 272 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 272 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 272 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 272 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 272 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 272 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 272 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 272 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 272 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 272 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 272 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 272 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 272 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 272 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 272 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 272 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 272 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 272 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 272 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 272. -/
theorem checked : Rows 272 273 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row272

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
