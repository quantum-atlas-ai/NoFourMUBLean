import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row382

private def orth (j : Nat) : Nat := (if j < 407 then (if j = 400 then 0x9ca6b00605b1b3cd40a8358ea65f88b4650 else 0) else (if j = 407 then 0x62a196a6e9b798ac1401751fcb074232964 else 0))
private def unbiased (j : Nat) : Nat := (if j < 324 then (if j < 166 then (if j < 68 then (if j < 26 then (if j = 13 then 0x803ffd62288c7102dc88bb4f2317ec5c1ff else 0) else (if j < 55 then (if j = 26 then 0x803faeb959596f15bd34b51654afff3fd9f else 0) else (if j = 55 then 0x803ff6156ee75204cf1d3792fc9a3549f71 else 0))) else (if j < 90 then (if j < 82 then (if j = 68 then 0x803ffd4d3d56b4c5a161c6d6a4ffd23dd73 else 0) else (if j = 82 then 0x803ffd288721b2291242c49e16e3d4218fb else 0)) else (if j < 123 then (if j = 90 then 0x803ff6e3543f4c7d79d22e3636524cc38f7 else 0) else (if j = 123 then 0x803ff7678c3c500c91862eb2665642cbd1a else 0)))) else (if j < 238 then (if j < 179 then (if j < 175 then (if j = 166 then 0x803ff77e10cd4a73a74b2ecdcd126861339 else 0) else (if j = 175 then 0x803ffdc0d526b1d80604c01bd67bf426917 else 0)) else (if j < 234 then (if j = 179 then 0x803ffe015d4fb1762147bd16550bea3c98a else 0) else (if j = 234 then 0x803ffcf9fe8073a40c86c35073b7c554de6 else 0))) else (if j < 255 then (if j < 250 then (if j = 238 then 0x803ff52171cc12061f6f48d33d2a2343f2e else 0) else (if j = 250 then 0x800019de245fdac886187aa53636038ce00 else 0)) else (if j < 294 then (if j = 255 then 0x803ff3eac91b3c49d5974956aadfb254db6 else 0) else (if j = 294 then 0x803ff6cdefd80c239b552d4d2d1e5e5a36c else 0))))) else (if j < 365 then (if j < 351 then (if j < 345 then (if j = 324 then 0x803ffd8d96763133f51fbc55547b7f5b9af else 0) else (if j < 348 then (if j = 345 then 0x803ff869e8d54c02e3312b4f4d061b6d74f else 0) else (if j = 348 then 0x800019025288652619769ce1e80ea754d73 else 0))) else (if j < 354 then (if j < 353 then (if j = 351 then 0x803ff63d68cd15e4276e44527d35dc55f49 else 0) else (if j = 353 then 0x800018c1a074df687a499158b69abd73dfd else 0)) else (if j < 355 then (if j = 354 then 0x800019753a701fe83e9a8856e60afc77e13 else 0) else (if j = 355 then 0x803ffe02bd2e524cd0b3fa52c4f9ad59a99 else 0)))) else (if j < 398 then (if j < 381 then (if j < 366 then (if j = 365 then 0x803ffb157a39ed7267693c9cb635e7a8f2d else 0) else (if j = 366 then 0x80001629868364790a5950d7a9de5e7828e else 0)) else (if j < 388 then (if j = 381 then 0x8000198667881745ce317d61296df150e6b else 0) else (if j = 388 then 0x8000194e4c6adff65e1f6ba2a67636955ff else 0))) else (if j < 403 then (if j < 401 then (if j = 398 then 0x803ff4face42b9ea74af57d7ca3fd34b197 else 0) else (if j = 401 then 0x800013f0b3a46aea3a8441d07a2e4f996b4 else 0)) else (if j < 405 then (if j = 403 then 0x801aa953f4872300056c5215b71abfae620 else 0) else (if j = 405 then 0x803ff318f5993bd3cf325f59d4df9ba3587 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 382 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 382 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 382 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 382 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 382 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 382 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 382 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 382 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 382 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 382 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 382 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 382 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 382 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 382 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 382 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 382 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 382 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 382 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 382 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 382 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 382 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 382 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 382 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 382 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 382 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 382 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 382. -/
theorem checked : Rows 382 383 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row382

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
