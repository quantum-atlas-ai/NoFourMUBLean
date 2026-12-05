import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source027

private def o (j : Nat) : Nat :=
  (if j < 141 then (if j = 57 then 0xc34563ece88832de3d435fab2433b9c2c01 else 0) else (if j < 407 then (if j = 141 then 0x93fff3378ecd61f47d330cb1ff81049e551 else 0) else (if j = 407 then 0x5fde775eacb15bebe401841f2abb1333570 else 0)))

private def u (j : Nat) : Nat :=
  (if j < 327 then (if j < 199 then (if j = 48 then 0x8000155ea56cdc683a7d42e57b06787fd66 else 0) else (if j < 315 then (if j = 199 then 0x8000195acb97dd442da067233b26b56611b else 0) else (if j = 315 then 0x80001abd7c5999f7e2d75a1bea5ac37a996 else 0))) else (if j < 385 then (if j < 368 then (if j = 327 then 0x8031fdede87464c00680349607467eabed1 else 0) else (if j = 368 then 0x803d9852bd144c7ffe18223569a64ab449e else 0)) else (if j < 401 then (if j = 385 then 0x803a656f9a51801c66ab3c2e685a33c54cb else 0) else (if j = 401 then 0x8009632001b8acca82e84190597e7ea4288 else 0))))

private theorem window0 : allNat 16 (fun k => tests 27 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 27 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 27 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 27 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 27 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 27 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 27 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 27 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 27 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 27 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 27 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 27 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 27 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 27 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 27 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 27 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 27 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 27 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 27 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 27 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 27 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 27 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 27 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 27 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 27 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 27 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 27 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 27 28 := singleton ⟨o, u, all_pairs⟩

end Source027

theorem span027 : Span 27 28 := Source027.checked

#print axioms span027
run_cmd do
  for ax in ← Lean.collectAxioms ``span027 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
