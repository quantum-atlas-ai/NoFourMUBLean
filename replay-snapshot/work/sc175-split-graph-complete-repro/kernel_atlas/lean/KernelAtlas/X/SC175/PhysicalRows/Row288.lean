import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row288

private def orth (j : Nat) : Nat := (if j < 177 then (if j < 84 then (if j < 58 then (if j < 2 then (if j = 0 then 0xb2f83214fffca6fad5866d68e4159f9c2d else 0) else (if j < 14 then (if j = 2 then 0x8c01e5b32347534ffd213f3e256d50d1d2f else 0) else (if j = 14 then 0xe5bc53df775f57b26fff33bda309776af75 else 0))) else (if j < 67 then (if j < 59 then (if j = 58 then 0xeb7714d3717d97e0fba933bff589063c7da else 0) else (if j = 59 then 0x7f001f54f14a137f5d04f751e4650ff2514 else 0)) else (if j < 75 then (if j = 67 then 0x920014db7b594ecfd9084d3a743534f1d1d else 0) else (if j = 75 then 0x77c01f65563c178f4499dbd3665472f9171 else 0)))) else (if j < 128 then (if j < 117 then (if j < 97 then (if j = 84 then 0x1838a5295cfb0cfffca0401e9ec56de007a else 0) else (if j = 97 then 0xc685e7c7484c3d71596a56fff30fc73793d else 0)) else (if j < 124 then (if j = 117 then 0x91003ffd60374f3f70f6e39e060457e9914 else 0) else (if j = 124 then 0x9bc01f2d904d0e7f28c0cedeb5ec49e0596 else 0))) else (if j < 155 then (if j < 147 then (if j = 128 then 0x1af5d48591fc49ffa0d5605fad15a6e6401 else 0) else (if j = 147 then 0x5ac13dd5becc5af51cd680e4db9aeffc61 else 0)) else (if j < 160 then (if j = 155 then 0xab801737593ebc22518a46bc23d3a755135 else 0) else (if j = 160 then 0x8b0014db245c8effe94b4e3c648193d6cf4 else 0))))) else (if j < 251 then (if j < 235 then (if j < 204 then (if j < 191 then (if j = 177 then 0xa2c16607554a7ff2317739f9f303916e171 else 0) else (if j = 191 then 0xb44017b34d25ff63815a243eb45345551d8 else 0)) else (if j < 229 then (if j = 204 then 0xe1b3050f49749761a3c431fff4bd6f49f74 else 0) else (if j = 229 then 0xe7123e509ffcf1fad245195df9918ec4ae else 0))) else (if j < 247 then (if j < 237 then (if j = 235 then 0xd5bff5ab684cd991cff02cb5f4d90973fe2 else 0) else (if j = 237 then 0xa380557b4248942ffcfd493c64ccf4df173 else 0)) else (if j < 250 then (if j = 247 then 0x89401e956746142ed4e5e495f5ccc2d9974 else 0) else (if j = 250 then 0x7a8015e3764ad25f78e53ab8e5ad24ef53c else 0)))) else (if j < 302 then (if j < 266 then (if j < 258 then (if j = 251 then 0x26f724859cffcf0f1c8d5ae7ad7950d5c16 else 0) else (if j = 258 then 0x9b801ef53854ccef311eeb9df400dcdcd24 else 0)) else (if j < 279 then (if j = 266 then 0xa6039483195b509ffd51553f44015dcb52d else 0) else (if j = 279 then 0x98c01543395b7c420dc351f6b3339776d10 else 0))) else (if j < 339 then (if j < 337 then (if j = 302 then 0x6dd37104f88b1f95a7598b1fad41ffcbe else 0) else (if j = 337 then 0xb70396c3535e3db0c579643b9297ff42909 else 0)) else (if j < 388 then (if j = 339 then 0x83264395bf0c71ffd6450d53ed5aae387d else 0) else (if j = 388 then 0xa78665e2f152544f9525483ff4e543b7987 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 385 then (if j = 339 then 0x800019d654731d651a508cdb070a317b23e else 0) else (if j < 388 then (if j = 385 then 0x800513ef7f81c01a26f5911f264d659ba63 else 0) else (if j = 388 then 0x800018f24e7a6a33b9fc92cfb92a4a8cdf3 else 0))) else (if j < 394 then (if j = 392 then 0x80357b721b8b210006ccb38a0a91de9b9a3 else 0) else (if j < 401 then (if j = 394 then 0x800018c63e901209d1bd8f937955be99e10 else 0) else (if j = 401 then 0x800017b49da2a6d96e249516189a369b982 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 288 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 288 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 288 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 288 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 288 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 288 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 288 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 288 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 288 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 288 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 288 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 288 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 288 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 288 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 288 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 288 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 288 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 288 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 288 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 288 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 288 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 288 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 288 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 288 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 288 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 288 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 288. -/
theorem checked : Rows 288 289 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row288

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
