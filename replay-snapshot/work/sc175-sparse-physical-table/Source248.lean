import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source248

private def o (j : Nat) : Nat :=
  (if j < 153 then (if j < 89 then (if j < 37 then (if j < 15 then (if j < 10 then (if j = 8 then 0x2379c3ad1deed7433ffb47934ed0c84cfff else 0) else (if j = 10 then 0x837ff39bf53353f4d3e53fbe5614f0387c8 else 0)) else (if j < 34 then (if j = 15 then 0x23b6dda52bda2265bc6fdf0e7ffcf85c535 else 0) else (if j = 34 then 0x767ff527de511b71039e49354a80e62d34e else 0))) else (if j < 74 then (if j < 61 then (if j = 37 then 0x843ff4cfcc43d7034fae40fa77790f3a781 else 0) else (if j = 61 then 0x7e3ff63941463294c7c04a523527ac5975b else 0)) else (if j < 81 then (if j = 74 then 0x51c2067d22d8d57ffc854e4faf047ddfe0f else 0) else (if j = 81 then 0x6bc016892ce017efd43f3553de248bf6dff else 0)))) else (if j < 133 then (if j < 108 then (if j < 106 then (if j = 89 then 0x33f584f521d057b3dfef45129ffcfa6373d else 0) else (if j = 106 then 0x2f7594b911d6d4a4abf25513effced4bb54 else 0)) else (if j < 121 then (if j = 108 then 0x8abff664fa5576f393c5145ac6874e5b7a7 else 0) else (if j = 121 then 0x7fbff403f9471393fbb53d38572d6423bca else 0))) else (if j < 143 then (if j < 137 then (if j = 133 then 0x590016852bc956bf3cd55450fcecafe4a24 else 0) else (if j = 137 then 0x660015f5a1dc50af58914a0faf70baea59f else 0)) else (if j < 146 then (if j = 143 then 0x7b7ff6093341f6146bca329435ff974f3a1 else 0) else (if j < 148 then (if j = 146 then 0x7d7ff9093f3f6fc377a8545501f7945c7dc else 0) else (if j = 148 then 0x824016c57ad3578e048f35971e68c5ec1a9 else 0)))))) else (if j < 300 then (if j < 241 then (if j < 198 then (if j < 173 then (if j = 153 then 0x373ab578dbe496f393e22b567e090758fff else 0) else (if j = 173 then 0x26fbfcf504e4a9255445ffd08fd97a3f88a else 0)) else (if j < 219 then (if j = 198 then 0x407a259ccdd35ba31bff36968ff4b66f74d else 0) else (if j = 219 then 0x8cfff9310e4d71f31f8b389b929b6861bd1 else 0))) else (if j < 249 then (if j < 246 then (if j = 241 then 0x88fff6d52554f37357c72bd675837767377 else 0) else (if j = 246 then 0x817ff865002f7674979e4898b22fb545bfd else 0)) else (if j < 255 then (if j = 249 then 0x838015a58fd8d8af684243161fb074ff536 else 0) else (if j < 285 then (if j = 255 then 0x7b3f070d132a7784d3d65911739bff44b8e else 0) else (if j = 285 then 0x747ff313c34196750fc84e39761d08327da else 0))))) else (if j < 347 then (if j < 334 then (if j < 320 then (if j = 300 then 0x763f23bfff4c94a30fd34575c9d12f16395 else 0) else (if j = 320 then 0x74bc6427bd3e56e51f8c42b635c54537bff else 0)) else (if j < 343 then (if j = 334 then 0x243733b94cda1663e7ff530fefacff54b7b else 0) else (if j = 343 then 0x18b8bde171e0a275b401fdcb5fc963444ee else 0))) else (if j < 363 then (if j < 360 then (if j = 347 then 0x253934112ce516934fff3990de951759bec else 0) else (if j = 360 then 0x36bc0500bee8989363ff3a979f1cb252fd9 else 0)) else (if j < 378 then (if j = 363 then 0x47c115c55ed2926ffcc366cc3f408bdb1dc else 0) else (if j < 399 then (if j = 378 then 0x367b554909d958b2dfff2e129fb0fb6e380 else 0) else (if j = 399 then 0x7fbff493f738d6136fc63778e7f91b2c7cc else 0)))))))

private def u (j : Nat) : Nat :=
  (if j < 392 then (if j < 376 then (if j = 327 then 0x803d5c2ac5986e23b40147f590d6b582a94 else 0) else (if j < 391 then (if j = 376 then 0x8000189d5c8fe3bbbd15769ea639f8ae1ff else 0) else (if j = 391 then 0x800016e1c05374670234571898764299e54 else 0))) else (if j < 394 then (if j = 392 then 0x803ffd31075ca4f7f1f062f096cd0f756d5 else 0) else (if j < 406 then (if j = 394 then 0x803ffbcefba29178086f529c85c6c6716f2 else 0) else (if j = 406 then 0x803d4ee19b98882ac518ffe1c3557a5224d else 0))))

private theorem window0 : allNat 16 (fun k => tests 248 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 248 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 248 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 248 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 248 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 248 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 248 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 248 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 248 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 248 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 248 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 248 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 248 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 248 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 248 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 248 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 248 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 248 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 248 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 248 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 248 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 248 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 248 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 248 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 248 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 248 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 248 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 248 249 := singleton ⟨o, u, all_pairs⟩

end Source248

theorem span248 : Span 248 249 := Source248.checked

#print axioms span248
run_cmd do
  for ax in ← Lean.collectAxioms ``span248 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
