import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source223

private def o (j : Nat) : Nat :=
  (if j < 145 then (if j = 6 then 0xbdc8c80f02e35643d9154f76fb9c016d6b6 else 0) else (if j < 398 then (if j = 145 then 0xb9c8968afae45fc295324ab3bc3801756b6 else 0) else (if j = 398 then 0xac1fbb22397f94aed801b922c8c1431a715 else 0)))

private def u (j : Nat) : Nat :=
  (if j < 368 then (if j < 282 then (if j < 246 then (if j = 188 then 0x800019038eb619025935b5f718cce3391be else 0) else (if j = 246 then 0x800015e1759527b69a9eb1a148215350a89 else 0)) else (if j < 315 then (if j = 282 then 0x800015dea95b66da5d70aae7e57d6680611 else 0) else (if j < 350 then (if j = 315 then 0x80001c2a12521096cee0bb6b2714ee5fa30 else 0) else (if j = 350 then 0x800015e5c06e6b89fdd7ae6757a971651e3 else 0)))) else (if j < 403 then (if j < 393 then (if j = 368 then 0x803ffbc07801364bc240f91a873ec62fd20 else 0) else (if j < 397 then (if j = 393 then 0x80001d41e27a34829cf799a357a1686667c else 0) else (if j = 397 then 0x803ff7e497d46e6c90158e765cac7d59554 else 0))) else (if j < 405 then (if j = 403 then 0x800018e34b9e95029e0c761f6655daa2a3a else 0) else (if j < 407 then (if j = 405 then 0x803aec549f778fb9fef4ffddd6e8ea50a3e else 0) else (if j = 407 then 0x803e8006e57ce0bfc929dfa2f6c8ca18b75 else 0)))))

private theorem window0 : allNat 16 (fun k => tests 223 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 223 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 223 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 223 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 223 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 223 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 223 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 223 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 223 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 223 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 223 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 223 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 223 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 223 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 223 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 223 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 223 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 223 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 223 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 223 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 223 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 223 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 223 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 223 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 223 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 223 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 223 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 223 224 := singleton ⟨o, u, all_pairs⟩

end Source223

theorem span223 : Span 223 224 := Source223.checked

#print axioms span223
run_cmd do
  for ax in ← Lean.collectAxioms ``span223 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
