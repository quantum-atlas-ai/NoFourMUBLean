import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row166
private def orth (j : Nat) : Nat := (if j < 275 then (if j = 245 then 0xdd6da6db3be09b535104343b9cc8017ba56 else 0) else (if j = 275 then 0xe3ab67092a34977e134736e4867801e0fba else 0))
private def unbiased (j : Nat) : Nat := (if j < 382 then (if j < 327 then (if j = 315 then 0x80001e622a4c4c262ac1d72706ccbc58e62 else 0) else (if j = 327 then 0x803ff952f25a5d23ae95b49555ad8255b96 else 0)) else (if j < 403 then (if j = 382 then 0x803ff2ecdcd12686133977e10cd4a73a74b else 0) else (if j = 403 then 0x80001d3fb9460e434e298d2564052aafe8c else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 166 orth unbiased (166 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 2 (fun d => checkPair 166 orth unbiased (166 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 166 pass both released edge tests. -/
theorem checked : Rows 166 167 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row166

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
