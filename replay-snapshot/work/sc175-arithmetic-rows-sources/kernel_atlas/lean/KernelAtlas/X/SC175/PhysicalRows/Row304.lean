import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row304

private def orth (j : Nat) : Nat := (if j < 190 then (if j < 97 then (if j < 43 then (if j < 16 then (if j < 2 then (if j = 0 then 0x773ff391057438e50379571783ab7646fb1 else 0) else (if j = 2 then 0xea6ebdad1d5c8f8ffd10ed8da5f5d2d60c8 else 0)) else (if j < 35 then (if j = 16 then 0x7b3fa3e3ff4c76b43d5f7a7a035b7733d5b else 0) else (if j = 35 then 0xa2401e0d02e3cec58d9dea12ed558f5f8c8 else 0))) else (if j < 77 then (if j < 67 then (if j = 43 then 0x793bc3d7ff4c3535493768b6c33bba325a2 else 0) else (if j = 67 then 0xf8725ea910638a7ffd11eb51235dbbf90cb else 0)) else (if j < 84 then (if j = 77 then 0xdbb3dceca6627e846994ffd8d3131f6190b else 0) else (if j = 84 then 0x833ff4810dae33d39af823dd2447b662b4d else 0)))) else (if j < 149 then (if j < 128 then (if j < 109 then (if j = 97 then 0xd6f91ef4df4ffad4f13cde9582ffff43164 else 0) else (if j = 109 then 0x7e3ce2efff4a38455d43683b5353a43c143 else 0)) else (if j < 147 then (if j = 128 then 0x753ff28d099d76352f301f57d5abc14a3b3 else 0) else (if j = 147 then 0x743ff4212b6b37f5af375b9524e31551bae else 0))) else (if j < 160 then (if j < 155 then (if j = 149 then 0x80821d1d26d308b6063bffd31d08c661542 else 0) else (if j = 155 then 0xf0b83f7cb64b3f838566fcd532c3ff478ec else 0)) else (if j < 177 then (if j = 160 then 0xf1ed6d4c9c724f7ffd52e50f951240d04ae else 0) else (if j = 177 then 0xecf54e9caa52fff36d8afb949147c762d25 else 0))))) else (if j < 279 then (if j < 230 then (if j < 210 then (if j < 191 then (if j = 190 then 0x7bff9363ff3a37f5ad5762f933f3dd31147 else 0) else (if j = 191 then 0xce350d0518513db4d551ffd474b31350d38 else 0)) else (if j < 229 then (if j = 210 then 0x89401dd08bc7d4a52a4ee6db3c9cf26d0e5 else 0) else (if j = 229 then 0x83bff4a4e5827853cf71571c122b8f57b6b else 0))) else (if j < 250 then (if j < 237 then (if j = 230 then 0x67801dfcd0c64c558a71f2178e2c9d50956 else 0) else (if j = 237 then 0xec776dfd4d670c1f98f1ffd1147952e74e3 else 0)) else (if j < 251 then (if j = 250 then 0xefed9e1d4e60c8effd1cff51048969e90c4 else 0) else (if j = 251 then 0x7f3fc2d0d496f754738c2d9b43c3ff45793 else 0)))) else (if j < 325 then (if j < 299 then (if j < 290 then (if j = 279 then 0xfa351f60755bbe72c9acf1192113ff63cd7 else 0) else (if j = 290 then 0x80001e0521cd0da621c9e0157dc55c4a134 else 0)) else (if j < 302 then (if j = 299 then 0x763db417ff36b6060d3f70351463b4209a0 else 0) else (if j = 302 then 0x83fff529246838e453506c9822d3315eb6d else 0))) else (if j < 358 then (if j < 337 then (if j = 325 then 0x833c6427ff517583f55e87f633177a3057e else 0) else (if j = 337 then 0xd9344eccbe6136f4c969ced9228fff4f156 else 0)) else (if j < 371 then (if j = 358 then 0xd87c6eacf648ff348129ffd2f4e79d35927 else 0) else (if j = 371 then 0x87bff327f459f803c969773b42df894591b else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 177 then (if j < 97 then (if j = 77 then 0x80001891eb945508ce1c60a9b719db949f0 else 0) else (if j = 97 then 0x80001512a172a169e5c271abc6c183a51b8 else 0)) else (if j < 251 then (if j = 177 then 0x800017ae79965c26f9c26c6ab7a1a892dc8 else 0) else (if j < 339 then (if j = 251 then 0x80001a79986963c7edee9766a6a99099d98 else 0) else (if j = 339 then 0x800019e6937d91f7d1eb9a67e6f9849cd64 else 0)))) else (if j < 390 then (if j < 385 then (if j = 379 then 0x803a2ef9fb0059c92a60d026e4fd43b88ee else 0) else (if j = 385 then 0x8000168ec895d7d62e368166490e3d5e99c else 0)) else (if j < 392 then (if j = 390 then 0x8000173e1995e6486d416468b56e63955d2 else 0) else (if j < 397 then (if j = 392 then 0x803ff7f5a58a506607ae952ed2ba49c70ad else 0) else (if j = 397 then 0x803cb537ff63142b8106837ac73d4f7e52f else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 304 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 304 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 304 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 304 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 304 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 304 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 304 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 304 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 304 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 304 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 304 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 304 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 304 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 304 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 304 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 304 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 304 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 304 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 304 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 304 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 304 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 304 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 304 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 304 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 304 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 304 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 304. -/
theorem checked : Rows 304 305 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row304

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
