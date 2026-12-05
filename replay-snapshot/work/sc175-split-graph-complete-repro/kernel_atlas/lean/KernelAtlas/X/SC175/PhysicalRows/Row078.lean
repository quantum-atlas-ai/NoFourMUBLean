import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row078

private def orth (j : Nat) : Nat := (if j < 168 then (if j < 100 then (if j < 72 then (if j < 22 then (if j < 7 then (if j = 4 then 0x6a0013b3c75a95d263ed3a7db398f85efe3 else 0) else (if j = 7 then 0x82bfcea45550e16eb0feffd003fd33f2106 else 0)) else (if j < 46 then (if j = 22 then 0xfb9d483ff43781431462e7a741b9f78919 else 0) else (if j = 46 then 0x7afffda4b75ddb0e9d11eb5a63e101ddd3d else 0))) else (if j < 83 then (if j < 80 then (if j = 72 then 0x31be6467ff35574f78c142be850c79fd55e else 0) else (if j = 80 then 0x53c4d3bf8a5897e377ca403ff2ed4d67b5a else 0)) else (if j < 94 then (if j = 83 then 0x873ff5bce1f8579e1ccf55229de486df905 else 0) else (if j = 94 then 0x2b78f407ee4d55be18fb547784bce9ffd1f else 0)))) else (if j < 141 then (if j < 111 then (if j < 104 then (if j = 100 then 0x554013fbb332da53cfeb45b9b2b8f189b8a else 0) else (if j = 104 then 0x2937e43bc54a939f29003d7ff4d520e4925 else 0)) else (if j < 122 then (if j = 111 then 0x46004227de4857f3e7ff4c7ff16d2178f71 else 0) else (if j = 122 then 0x18334643c55c76a2453f57b8f39fff4ad02 else 0))) else (if j < 157 then (if j < 151 then (if j = 141 then 0x837ffd8cf960dcfd88f0d017a624c2eed3f else 0) else (if j = 151 then 0x2f3a7397eb3c576efd0a42fb35c8e2ffcef else 0)) else (if j < 158 then (if j = 157 then 0x8b3ff67115e25b7d3cbf4ba4dde8c6be54c else 0) else (if j = 158 then 0x1437e6bfff3738033d27387f243bc74ed1d else 0))))) else (if j < 265 then (if j < 203 then (if j < 180 then (if j < 178 then (if j = 168 then 0x883ff5611fed544e190a55241e10e5c58ed else 0) else (if j = 178 then 0x83bfff04924f9e4e5cf4e79655b8a6fe0f3 else 0)) else (if j < 182 then (if j = 180 then 0x80fff4b8a4f8140e896d56582e789efdcf1 else 0) else (if j = 182 then 0x82fff49113f0515e156d65ddfda4e6de4c3 else 0))) else (if j < 236 then (if j < 224 then (if j = 203 then 0x7380130ba6679893ab874fbd1404fb58396 else 0) else (if j = 224 then 0x847ff530e2e0d30e857d4519fefcf5dcd28 else 0)) else (if j < 259 then (if j = 236 then 0x8fbffdf4d84da4ada0c3e14f0664d7fe123 else 0) else (if j = 259 then 0x1037d5fbff383c0434d61efdc3b3a166583 else 0)))) else (if j < 275 then (if j < 268 then (if j < 267 then (if j = 265 then 0x4d43845fa53cd8433bff367cd2d5317ef7a else 0) else (if j = 267 then 0x733ffe984a5c9b5e6d4ff2d4d3fd3ef60d3 else 0)) else (if j < 271 then (if j = 268 then 0x1afa91dbfa4a543fe92b513ff41d0cfa0c2 else 0) else (if j = 271 then 0x3cf744e37340576f1918477ff518f1c9987 else 0))) else (if j < 321 then (if j < 297 then (if j = 275 then 0x25fff6cff433b30469423dfdd53f7948943 else 0) else (if j = 297 then 0x2d39f3f3ac46155fa50251bff400dae155c else 0)) else (if j < 359 then (if j = 321 then 0x7dbcee049856dfed9d27df90357530ffcf3 else 0) else (if j = 359 then 0x3db98543e346181dacc942340654deffd45 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 373 then (if j < 353 then (if j = 72 then 0x80001911a485a6b6e1df8f200821a96c663 else 0) else (if j < 354 then (if j = 353 then 0x800017d2c89dd9359dd3662959098e60684 else 0) else (if j = 354 then 0x8000161de49b606556cc6563f915cc67a7d else 0))) else (if j < 397 then (if j < 374 then (if j = 373 then 0x800017f317625c88299284e756e9ff5d24b else 0) else (if j = 374 then 0x80001bd52b9495a87a169e9cd885497fe50 else 0)) else (if j < 404 then (if j = 397 then 0x803ff65a8a80205ba4f263616b718b939a8 else 0) else (if j = 404 then 0x803ff52d9e7eddfa12bacba0f629657fdd5 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 78 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 78 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 78 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 78 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 78 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 78 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 78 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 78 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 78 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 78 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 78 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 78 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 78 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 78 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 78 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 78 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 78 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 78 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 78 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 78 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 78 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 78 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 78 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 78 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 78 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 78 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 78. -/
theorem checked : Rows 78 79 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row078

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
