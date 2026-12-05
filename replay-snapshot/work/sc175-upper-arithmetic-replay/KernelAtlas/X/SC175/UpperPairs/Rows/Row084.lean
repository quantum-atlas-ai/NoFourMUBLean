import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row084
private def orth (j : Nat) : Nat := (if j < 224 then (if j < 157 then (if j < 122 then (if j < 104 then (if j = 94 then 0x7dbf8356f53c59fa231e59b19285b04c3ff else 0) else (if j < 118 then (if j = 104 then 0x80ffa49b8d149599135d41fac27568527ff else 0) else (if j = 118 then 0x733ff3958032bfb5777842d438238329b80 else 0))) else (if j < 145 then (if j = 122 then 0xc007dffcd0de9554a13bd452ce8862681de else 0) else (if j < 151 then (if j = 145 then 0x763ff48d973639a5bb66571006e7a33bf59 else 0) else (if j = 151 then 0x7f3ff37b752d97883f6f4f75b4dd7d333e9 else 0)))) else (if j < 172 then (if j < 158 then (if j = 157 then 0xdf38745504ffd5f45f72494e4f090d5c7b7 else 0) else (if j < 168 then (if j = 158 then 0xb5457ffd27d850455121ddcf5dd4a15fdff else 0) else (if j = 168 then 0xd4f7d41112ff1215477b4c101e0d2d483ff else 0))) else (if j < 180 then (if j = 172 then 0xdafff38592f70cae3d586c056eed58d8188 else 0) else (if j < 182 then (if j = 180 then 0xc43ff25972fccb665bba6ecc3fbd48233c0 else 0) else (if j = 182 then 0xc178134d6df6d1363b455d509c8d6b3d3ff else 0))))) else (if j < 288 then (if j < 270 then (if j < 259 then (if j = 224 then 0xce3c43bd29fecc45ebaf530a8ffd55413b5 else 0) else (if j < 268 then (if j = 259 then 0xa905effd30ded3054cd2e40e3e58d851dda else 0) else (if j = 268 then 0x813b7362f5359a6a6b1d59f1c26d9354bff else 0))) else (if j < 271 then (if j = 270 then 0x7a3ff5b975337be4c7624815553f8437fd8 else 0) else (if j < 275 then (if j = 271 then 0x88fff4c3770c1798c380483da2a4fe64bcd else 0) else (if j = 275 then 0x94c01f851cdf91d628dee8502eecfa3fda9 else 0)))) else (if j < 322 then (if j < 292 then (if j = 288 then 0xe838a401e9ec56de007a5295cfb0cfffca0 else 0) else (if j < 304 then (if j = 292 then 0xcf3d03226de28d2d6916748d7ffd4be2484 else 0) else (if j = 304 then 0x7d3ff23dd2447b662b4d4810dae33d39af8 else 0))) else (if j < 374 then (if j < 373 then (if j = 322 then 0xf1fcd1c9d3f8902faced6d480ffccdfe107 else 0) else (if j = 373 then 0xc07ff33d7dfd8eb57f735f89be418139bf1 else 0)) else (if j < 395 then (if j = 374 then 0x8b401ff101eb97a4fc9cfb0e8eb9083f978 else 0) else (if j = 395 then 0x97001f8c9de69a7560e7ea12bf9cc849d58 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 395 then (if j = 112 then 0x80001ae1535d1eb8627eb297a9c64c5e187 else 0) else (if j = 395 then 0x800016a16d7a64e886938a1fd72a6174dde else 0))

private theorem window0 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 84 orth unbiased (84 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 4 (fun d => checkPair 84 orth unbiased (84 + (320 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 84 pass both released edge tests. -/
theorem checked : Rows 84 85 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row084

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
