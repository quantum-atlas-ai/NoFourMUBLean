import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source370

private def o (j : Nat) : Nat :=
  (if j = 393 then 0xaaf6d8b62f6a7595c133556ba83001fc5f4 else 0)

private def u (j : Nat) : Nat :=
  (if j < 342 then (if j < 255 then (if j < 66 then (if j = 51 then 0x803ffd09f566b51490badd0d33fb6b7e158 else 0) else (if j < 233 then (if j = 66 then 0x803ff89e58da07e1b72e42863c8e258cb19 else 0) else (if j = 233 then 0x803ffc18d02ab68879f9e85855670d5b906 else 0))) else (if j < 298 then (if j = 255 then 0x80001821813bebaa1e47b1d4f436688ba48 else 0) else (if j < 327 then (if j = 298 then 0x803ffcda1b8eb34188e0d18d738b748756f else 0) else (if j = 327 then 0x80001a52508a98a5062688a19a1d735d655 else 0)))) else (if j < 355 then (if j < 348 then (if j = 342 then 0x803ffc9de88635d2bccdd84ef3e3537c972 else 0) else (if j < 352 then (if j = 348 then 0x803ff48171843ec1fef45e16a4e3b4b655a else 0) else (if j = 352 then 0x8000178d8494a588d9ba73d588ba089125f else 0))) else (if j < 398 then (if j < 377 then (if j = 355 then 0x800019de7e6fdc580d84935bf766bf79975 else 0) else (if j = 377 then 0x800018d28195a0c60d659da0b7fa8c67557 else 0)) else (if j < 406 then (if j = 398 then 0x8000186d7258a6fa520eabd605466189a18 else 0) else (if j = 406 then 0x803ffc71846cc95f0556579076d9c6e9a7a else 0)))))

private theorem window0 : allNat 16 (fun k => tests 370 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 370 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 370 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 370 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 370 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 370 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 370 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 370 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 370 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 370 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 370 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 370 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 370 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 370 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 370 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 370 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 370 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 370 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 370 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 370 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 370 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 370 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 370 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 370 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 370 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 370 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 370 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 370 371 := singleton ⟨o, u, all_pairs⟩

end Source370

theorem span370 : Span 370 371 := Source370.checked

#print axioms span370
run_cmd do
  for ax in ← Lean.collectAxioms ``span370 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
