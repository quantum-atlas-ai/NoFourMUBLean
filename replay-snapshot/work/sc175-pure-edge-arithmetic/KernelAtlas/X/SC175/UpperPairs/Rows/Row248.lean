import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row248
private def orth (j : Nat) : Nat := (if j < 343 then (if j < 300 then (if j < 255 then (if j = 249 then 0x838015a58fd8d8af684243161fb074ff536 else 0) else (if j < 285 then (if j = 255 then 0x7b3f070d132a7784d3d65911739bff44b8e else 0) else (if j = 285 then 0x747ff313c34196750fc84e39761d08327da else 0))) else (if j < 320 then (if j = 300 then 0x763f23bfff4c94a30fd34575c9d12f16395 else 0) else (if j < 334 then (if j = 320 then 0x74bc6427bd3e56e51f8c42b635c54537bff else 0) else (if j = 334 then 0x243733b94cda1663e7ff530fefacff54b7b else 0)))) else (if j < 363 then (if j < 347 then (if j = 343 then 0x18b8bde171e0a275b401fdcb5fc963444ee else 0) else (if j < 360 then (if j = 347 then 0x253934112ce516934fff3990de951759bec else 0) else (if j = 360 then 0x36bc0500bee8989363ff3a979f1cb252fd9 else 0))) else (if j < 378 then (if j = 363 then 0x47c115c55ed2926ffcc366cc3f408bdb1dc else 0) else (if j < 399 then (if j = 378 then 0x367b554909d958b2dfff2e129fb0fb6e380 else 0) else (if j = 399 then 0x7fbff493f738d6136fc63778e7f91b2c7cc else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 376 then (if j = 327 then 0x803d5c2ac5986e23b40147f590d6b582a94 else 0) else (if j < 391 then (if j = 376 then 0x8000189d5c8fe3bbbd15769ea639f8ae1ff else 0) else (if j = 391 then 0x800016e1c05374670234571898764299e54 else 0))) else (if j < 394 then (if j = 392 then 0x803ffd31075ca4f7f1f062f096cd0f756d5 else 0) else (if j < 406 then (if j = 394 then 0x803ffbcefba29178086f529c85c6c6716f2 else 0) else (if j = 406 then 0x803d4ee19b98882ac518ffe1c3557a5224d else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 248 orth unbiased (248 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 248 orth unbiased (248 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 248 orth unbiased (248 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 248 orth unbiased (248 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 248 orth unbiased (248 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 248 orth unbiased (248 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 248 orth unbiased (248 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 248 orth unbiased (248 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 248 orth unbiased (248 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 248 orth unbiased (248 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 248 pass both released edge tests. -/
theorem checked : Rows 248 249 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row248

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
