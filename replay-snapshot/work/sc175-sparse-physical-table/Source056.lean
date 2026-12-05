import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source056

private def o (j : Nat) : Nat :=
  (if j < 141 then (if j = 117 then 0xaf856654d8379e8d6b73005a4a14f3eb736 else 0) else (if j = 141 then 0x8fba638b81e1dd23915f10f73ffcff8a123 else 0))

private def u (j : Nat) : Nat :=
  (if j < 327 then (if j < 233 then (if j < 199 then (if j = 39 then 0x800019f6296b174a35ad6b1e47aa6ab5d45 else 0) else (if j = 199 then 0x8000189abd90dd4539b8665d187e9d99177 else 0)) else (if j < 276 then (if j = 233 then 0x8000f4b88b4bea5ffe74500875f2bced64c else 0) else (if j < 315 then (if j = 276 then 0x8000143ce18832abbdd83814792f64b315e else 0) else (if j = 315 then 0x80001b0166495a58b2e368145722abad5f4 else 0)))) else (if j < 368 then (if j < 345 then (if j = 327 then 0x8030dd5dec72a5a006973cd4d71252b4ed8 else 0) else (if j = 345 then 0x803cda7e52e2c94006ef1609fcb643a330c else 0)) else (if j < 385 then (if j = 368 then 0x803ff746e819cf4fedf134b41805dbd28c6 else 0) else (if j < 401 then (if j = 385 then 0x803ff34ffe5880ec9a99486f4769cfdb4d4 else 0) else (if j = 401 then 0x800ab2e801b92d1b0ece3d8e996298a8291 else 0)))))

private theorem window0 : allNat 16 (fun k => tests 56 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 56 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 56 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 56 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 56 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 56 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 56 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 56 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 56 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 56 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 56 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 56 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 56 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 56 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 56 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 56 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 56 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 56 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 56 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 56 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 56 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 56 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 56 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 56 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 56 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 56 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 56 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 56 57 := singleton ⟨o, u, all_pairs⟩

end Source056

theorem span056 : Span 56 57 := Source056.checked

#print axioms span056
run_cmd do
  for ax in ← Lean.collectAxioms ``span056 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
