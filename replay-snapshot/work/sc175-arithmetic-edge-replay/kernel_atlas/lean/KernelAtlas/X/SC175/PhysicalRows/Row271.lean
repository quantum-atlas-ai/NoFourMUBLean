import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row271

private def orth (j : Nat) : Nat := (if j < 150 then (if j < 99 then (if j < 59 then (if j < 25 then (if j = 0 then 0x747ff333e96c8ea4f7725b3bf2c95243fc2 else 0) else (if j < 31 then (if j = 25 then 0xac801f34a36d584d0914db1d558cede88cc else 0) else (if j = 31 then 0xbe37738fff52900c71b9697553356cef511 else 0))) else (if j < 78 then (if j < 75 then (if j = 59 then 0x8ebfd42feb31bfe594e0007df557736fd99 else 0) else (if j = 75 then 0x8a7e75d7ce34fd3484f626fff4abab4a169 else 0)) else (if j < 84 then (if j = 78 then 0xc3774477ff518f1c99874e37340576f1918 else 0) else (if j = 84 then 0x777ff483da2a4fe64bcd4c3770c1798c380 else 0)))) else (if j < 128 then (if j < 117 then (if j = 99 then 0xcf39c453ff42121d596e4b3de3a14ddfd43 else 0) else (if j < 124 then (if j = 117 then 0x897ff433f3347b754928233925b7b368122 else 0) else (if j = 124 then 0x7d3ff37fe649bf6429152d3e2373d462532 else 0))) else (if j < 144 then (if j < 136 then (if j = 128 then 0x7f7ff4dbe549d02463a441faf3613a58bd7 else 0) else (if j = 136 then 0xc03574dfff53524b797a5a30b45d55f993a else 0)) else (if j < 147 then (if j = 144 then 0xd3745533ff40950ccd314138b4a52bed567 else 0) else (if j = 147 then 0x757e23dfc0740ca4579a4c3ff2c58a3abac else 0))))) else (if j < 230 then (if j < 200 then (if j < 162 then (if j = 150 then 0x7b801e54586c1edd5521ee53e3c551f94e2 else 0) else (if j < 163 then (if j = 162 then 0xcb379403ff4a130cd1755eb7e33529f0950 else 0) else (if j = 163 then 0x8d001e2c527dd67c9d9ee35c93b96ee68b4 else 0))) else (if j < 210 then (if j < 208 then (if j = 200 then 0x7d3ff24fd54b3d55793920f654a3bb83927 else 0) else (if j = 208 then 0xce31f4e7ff4256bbe95b4ab055ed31fb937 else 0)) else (if j < 229 then (if j = 210 then 0xf23a263867ffcebe259756dc9e70c8f34aa else 0) else (if j = 229 then 0x6effe2f7ff4e0ea60fa067387095726f78a else 0)))) else (if j < 290 then (if j < 251 then (if j < 247 then (if j = 230 then 0xe4f416d801e6d5fd7def3cd4af34d0f4d53 else 0) else (if j = 247 then 0x887fa47bfb36bff478f0103fb42faf70149 else 0)) else (if j < 287 then (if j = 251 then 0x77bff487d934d31603815cf2a2a1257cfa4 else 0) else (if j = 287 then 0x8cc0ef74196d195cf186edd484bd53ffc7f else 0))) else (if j < 339 then (if j < 302 then (if j = 290 then 0xcff606d45accd28cb26a4a4f1ddd0bffd66 else 0) else (if j = 302 then 0x72fff2b3f26b0c953b9e5c7f20d9865538d else 0)) else (if j < 348 then (if j = 339 then 0x75fff41ff1584a94b3d2433be15d7a687c5 else 0) else (if j = 348 then 0x7e3ff5b7f331bcd4090b367a74d3ed53911 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 365 then (if j = 327 then 0x803ffc6e096cac21f9ea40e30c09fd90d8a else 0) else (if j = 365 then 0x803ff7622509acc5a7a85167ac3dc57b181 else 0)) else (if j < 390 then (if j = 379 then 0x803a2787ff41dbc8d92897b6b37a9f49994 else 0) else (if j < 393 then (if j = 390 then 0x80001992e79f1b8610fe93b054daa0401d7 else 0) else (if j = 393 then 0x80001b0a3f57ae93d1c592e5a5c66f59a15 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 271 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 271 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 271 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 271 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 271 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 271 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 271 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 271 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 271 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 271 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 271 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 271 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 271 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 271 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 271 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 271 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 271 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 271 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 271 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 271 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 271 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 271 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 271 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 271 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 271 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 271 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 271. -/
theorem checked : Rows 271 272 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row271

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
