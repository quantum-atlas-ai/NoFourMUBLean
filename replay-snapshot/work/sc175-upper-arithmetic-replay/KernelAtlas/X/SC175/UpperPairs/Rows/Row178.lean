import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row178
private def orth (j : Nat) : Nat := (if j < 247 then (if j < 230 then (if j < 208 then (if j < 204 then (if j = 200 then 0x10b46f80e864be72512bedd7b303ff4f4d1 else 0) else (if j = 204 then 0x80bffdb969ead1f5acf3d28d4d0a35600ed else 0)) else (if j < 210 then (if j = 208 then 0x81be3e19c65406efa10effd144b518f24e0 else 0) else (if j = 210 then 0x7d8011a130777b03ffdd4212740bf83abed else 0))) else (if j < 235 then (if j < 231 then (if j = 230 then 0x58801395136c7b62fbe3589871c7f5443a2 else 0) else (if j = 231 then 0x8a3ffdbda0dc50e5e0fbbf8eee6a114a142 else 0)) else (if j < 237 then (if j = 235 then 0x7a3ffdad01d51094aa0bee130d552a694f4 else 0) else (if j = 237 then 0xf72f3a3d4427c35552263785307ff30d6c else 0)))) else (if j < 344 then (if j < 266 then (if j < 258 then (if j = 247 then 0x213a5f8951463ff2990ffc4c6393ec55d23 else 0) else (if j = 258 then 0x2033bd8d2361bea3812affd65427405bce4 else 0)) else (if j < 290 then (if j = 266 then 0x7202d7dd53fe63e93e727f924fb33e4fe else 0) else (if j = 290 then 0x5ac013f96d49b9a413d17714d26b974778a else 0))) else (if j < 366 then (if j < 348 then (if j = 344 then 0x67c0121962567ba46bea67d13383d836fbb else 0) else (if j = 348 then 0x2bb70fd11e3f7ae43935de92f4f7ff3d526 else 0)) else (if j < 384 then (if j = 366 then 0x793ffe7115e70f64ad92e7d05db9bd5d8bc else 0) else (if j < 388 then (if j = 384 then 0x7c7ffe5d22dfca64b1f6fbcf9e98fe55d1d else 0) else (if j = 388 then 0xa725243d2503d658925483ff2b3fe48517 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 388 then (if j < 379 then (if j = 366 then 0x800017ee4c501fa79a996a60660a1591674 else 0) else (if j = 379 then 0x8034e7ea6f00706c35835e97e982e64ba94 else 0)) else (if j < 390 then (if j = 388 then 0x800019ea3174a2e5a1ed82d9e7e9db9163c else 0) else (if j < 407 then (if j = 390 then 0x8000195e3fb91688c0ef8260a8c1b2915c5 else 0) else (if j = 407 then 0x803aa69aa09756dfb80153dc544a28e5a1c else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 178 orth unbiased (178 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 178 orth unbiased (178 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 178 orth unbiased (178 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 178 orth unbiased (178 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 178 orth unbiased (178 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 178 orth unbiased (178 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 178 orth unbiased (178 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 178 orth unbiased (178 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 178 orth unbiased (178 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 178 orth unbiased (178 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 178 orth unbiased (178 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 178 orth unbiased (178 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 178 orth unbiased (178 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 178 orth unbiased (178 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 6 (fun d => checkPair 178 orth unbiased (178 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 178 pass both released edge tests. -/
theorem checked : Rows 178 179 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row178

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
