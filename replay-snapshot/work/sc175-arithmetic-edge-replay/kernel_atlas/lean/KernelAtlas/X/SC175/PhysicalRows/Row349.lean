import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row349

private def orth (j : Nat) : Nat := (if j < 106 then (if j < 34 then (if j < 15 then (if j < 8 then (if j = 3 then 0xf33462e3ff491583c3dd48bd3254ed723c1 else 0) else (if j < 10 then (if j = 8 then 0x7dfff4fce5ed543da57b689b7dbcc8e34e4 else 0) else (if j = 10 then 0xd676538fb34ad41f412e4ebff4091ce0528 else 0))) else (if j < 20 then (if j = 15 then 0x988014dbbb50bae3cd2a3b7ba2f7b064d59 else 0) else (if j < 28 then (if j = 20 then 0x76bffe5c71571dfe8d19fb95b3b12ee6105 else 0) else (if j = 28 then 0xf83143b3dd58d312b3f8353ff2d92b597e7 else 0)))) else (if j < 52 then (if j < 37 then (if j = 34 then 0xea775437ff32570f3cec427d95708ff4561 else 0) else (if j < 39 then (if j = 37 then 0xe9778443ff45d31f50d643ffa3e8d7f614f else 0) else (if j = 39 then 0x787f9f9038581bde4136f314d49505ffcbd else 0))) else (if j < 89 then (if j < 87 then (if j = 52 then 0xe8f852dfec719343139e493de3f4ef44bff else 0) else (if j = 87 then 0x8b4014dbd548b6346d554177b463a5720fa else 0)) else (if j < 101 then (if j = 89 then 0x847ff500a5da96ce35b94915bf68dede94f else 0) else (if j = 101 then 0x7d3fff04c2579b0decf4e2da05d4aded4fe else 0))))) else (if j < 300 then (if j < 198 then (if j < 121 then (if j = 106 then 0x84fff4b483f193ce81ae5216ff0cc0f34f8 else 0) else (if j < 138 then (if j = 121 then 0xd876c41bff53937dbd064e37b49129fe906 else 0) else (if j = 138 then 0x7d001637ae4a3613ad524a3cb4139150d35 else 0))) else (if j < 242 then (if j < 207 then (if j = 198 then 0x8ebff5f0cbe1da7ded11485feea0c0cb94c else 0) else (if j = 207 then 0xea73326fda5953140ff147fff161546c785 else 0)) else (if j < 285 then (if j = 242 then 0x85fffeecb652219dc4bde393c60cb7fb90e else 0) else (if j = 285 then 0xd43ad307ff46d44eed2659bce3d0eaf8d0c else 0)))) else (if j < 356 then (if j < 320 then (if j = 300 then 0xd97603cbf940577e0d1b4af7a5d4f3ffcf5 else 0) else (if j < 343 then (if j = 320 then 0xd03e1293ff5052af2d27533e13d946f44c5 else 0) else (if j = 343 then 0xa0c015b3c23ab9a49d262ebc54376f63976 else 0))) else (if j < 376 then (if j < 362 then (if j = 356 then 0xd8f6d2d7a1759723bb75503ff395364c376 else 0) else (if j = 362 then 0x7341765fca4db7c3391f4d7823efff4f512 else 0)) else (if j < 399 then (if j = 376 then 0xd7b3d44bfb4a562d5d125474e4fce7ffd3c else 0) else (if j = 399 then 0xe739b39bf63dd30fbd0d3dfff4d506f60f8 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 333 then (if j < 87 then (if j < 20 then (if j < 15 then (if j = 3 then 0x8000195d7d91a4d8059991a14875d9739e1 else 0) else (if j = 15 then 0x800017f5d3995cf80df89a6277d56771a4e else 0)) else (if j < 39 then (if j = 20 then 0x800018a668939a8689d770a9b8319361a7e else 0) else (if j < 52 then (if j = 39 then 0x800018226d7c58680a1277e917c5a461676 else 0) else (if j = 52 then 0x800017919d70e2ca2a0698e02751d8871d3 else 0)))) else (if j < 207 then (if j < 106 then (if j = 87 then 0x800018ed8b915be7326c9b2267d5506ea6f else 0) else (if j < 138 then (if j = 106 then 0x8000179a4d801eb82dd88d688645dc60a54 else 0) else (if j = 138 then 0x8000166df67cde2a26118d20d8215f80656 else 0))) else (if j < 251 then (if j = 207 then 0x80001945de9f5d58dd488de0f8edc272df2 else 0) else (if j < 255 then (if j = 251 then 0x803ff8160b57a97512b664e7b9b953a499f else 0) else (if j = 255 then 0x803ff5e5fb33fc3861e199ed738e5a8ed4a else 0))))) else (if j < 378 then (if j < 356 then (if j < 346 then (if j = 333 then 0x803ffdc0df8695aaed825232b65aa6635c4 else 0) else (if j < 348 then (if j = 346 then 0x80001ac576a8d396ce49a81f67f5746ba4a else 0) else (if j = 348 then 0x803ff66e3a5237e57a07c061065d079b1e5 else 0))) else (if j < 360 then (if j = 356 then 0x8000179204799f1ad18c94de57c1d987de1 else 0) else (if j < 368 then (if j = 360 then 0x800018bdbb59a876728d91e12615ff6c273 else 0) else (if j = 368 then 0x803ffa63581d9548563032779a750d42f08 else 0)))) else (if j < 393 then (if j < 385 then (if j = 378 then 0x800019fe7f7022453dcf9627d5a2325ce1f else 0) else (if j < 391 then (if j = 385 then 0x803ff87fb658094786552ff519b9715e699 else 0) else (if j = 391 then 0x800018d29a2ddfba11fb98a6d551638a651 else 0))) else (if j < 398 then (if j = 393 then 0x803ffb0d1ba4eab6ed2a73abb6491d752f4 else 0) else (if j < 400 then (if j = 398 then 0x803ffa954890ef3abc2fa02ad3a2488917f else 0) else (if j = 400 then 0x8000161676609e3bd5ac91a80599a17da3d else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 349 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 349 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 349 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 349 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 349 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 349 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 349 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 349 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 349 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 349 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 349 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 349 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 349 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 349 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 349 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 349 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 349 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 349 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 349 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 349 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 349 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 349 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 349 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 349 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 349 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 349 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 349. -/
theorem checked : Rows 349 350 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row349

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
