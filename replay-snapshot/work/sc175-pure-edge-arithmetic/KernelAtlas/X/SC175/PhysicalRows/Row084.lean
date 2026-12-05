import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row084

private def orth (j : Nat) : Nat := (if j < 158 then (if j < 76 then (if j < 53 then (if j < 22 then (if j < 12 then (if j = 6 then 0x7dfff4c19848faf48b453ed688433b44b40 else 0) else (if j = 12 then 0x79bfd561383c3ff41b7c31d9373363343a6 else 0)) else (if j < 45 then (if j = 22 then 0x9b823ffd0fdd56e528c4ebcd6fe0e453551 else 0) else (if j = 45 then 0xfe3cc3e930ffd3cf1cd34ccbaf18caffd84 else 0))) else (if j < 71 then (if j < 70 then (if j = 53 then 0x5f027c1f444c2887f401d8ae680908401ae else 0) else (if j = 70 then 0xde7f42ce0bf28f9df103600f0eb52fffcb4 else 0)) else (if j < 72 then (if j = 71 then 0xe43813ae07f0d00e18c55a8e1ffd0cf08e8 else 0) else (if j = 72 then 0x83bff4432235598847515735d4654f4ffa1 else 0)))) else (if j < 118 then (if j < 94 then (if j < 83 then (if j = 76 then 0x430a1d4b824f66b60c01e0b3b7a9003e161 else 0) else (if j = 83 then 0xd9fd53192effd1254ba95d105f70ed387dd else 0)) else (if j < 104 then (if j = 94 then 0x7dbf8356f53c59fa231e59b19285b04c3ff else 0) else (if j = 104 then 0x80ffa49b8d149599135d41fac27568527ff else 0))) else (if j < 145 then (if j < 122 then (if j = 118 then 0x733ff3958032bfb5777842d438238329b80 else 0) else (if j = 122 then 0xc007dffcd0de9554a13bd452ce8862681de else 0)) else (if j < 151 then (if j = 145 then 0x763ff48d973639a5bb66571006e7a33bf59 else 0) else (if j < 157 then (if j = 151 then 0x7f3ff37b752d97883f6f4f75b4dd7d333e9 else 0) else (if j = 157 then 0xdf38745504ffd5f45f72494e4f090d5c7b7 else 0)))))) else (if j < 271 then (if j < 182 then (if j < 172 then (if j < 168 then (if j = 158 then 0xb5457ffd27d850455121ddcf5dd4a15fdff else 0) else (if j = 168 then 0xd4f7d41112ff1215477b4c101e0d2d483ff else 0)) else (if j < 180 then (if j = 172 then 0xdafff38592f70cae3d586c056eed58d8188 else 0) else (if j = 180 then 0xc43ff25972fccb665bba6ecc3fbd48233c0 else 0))) else (if j < 259 then (if j < 224 then (if j = 182 then 0xc178134d6df6d1363b455d509c8d6b3d3ff else 0) else (if j = 224 then 0xce3c43bd29fecc45ebaf530a8ffd55413b5 else 0)) else (if j < 268 then (if j = 259 then 0xa905effd30ded3054cd2e40e3e58d851dda else 0) else (if j < 270 then (if j = 268 then 0x813b7362f5359a6a6b1d59f1c26d9354bff else 0) else (if j = 270 then 0x7a3ff5b975337be4c7624815553f8437fd8 else 0))))) else (if j < 304 then (if j < 288 then (if j < 275 then (if j = 271 then 0x88fff4c3770c1798c380483da2a4fe64bcd else 0) else (if j = 275 then 0x94c01f851cdf91d628dee8502eecfa3fda9 else 0)) else (if j < 292 then (if j = 288 then 0xe838a401e9ec56de007a5295cfb0cfffca0 else 0) else (if j = 292 then 0xcf3d03226de28d2d6916748d7ffd4be2484 else 0))) else (if j < 373 then (if j < 322 then (if j = 304 then 0x7d3ff23dd2447b662b4d4810dae33d39af8 else 0) else (if j = 322 then 0xf1fcd1c9d3f8902faced6d480ffccdfe107 else 0)) else (if j < 374 then (if j = 373 then 0xc07ff33d7dfd8eb57f735f89be418139bf1 else 0) else (if j < 395 then (if j = 374 then 0x8b401ff101eb97a4fc9cfb0e8eb9083f978 else 0) else (if j = 395 then 0x97001f8c9de69a7560e7ea12bf9cc849d58 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 395 then (if j = 112 then 0x80001ae1535d1eb8627eb297a9c64c5e187 else 0) else (if j = 395 then 0x800016a16d7a64e886938a1fd72a6174dde else 0))

private theorem window0 : allNat 16 (fun d => checkPair 84 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 84 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 84 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 84 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 84 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 84 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 84 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 84 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 84 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 84 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 84 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 84 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 84 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 84 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 84 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 84 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 84 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 84 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 84 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 84 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 84 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 84 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 84 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 84 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 84 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 84 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 84. -/
theorem checked : Rows 84 85 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row084

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
