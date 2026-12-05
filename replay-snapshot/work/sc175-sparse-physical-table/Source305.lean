import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source305

private def o (j : Nat) : Nat :=
  0

private def u (j : Nat) : Nat :=
  (if j < 324 then (if j < 208 then (if j < 26 then (if j = 13 then 0x800159d3dfa1d4925d47ab7ff94d601953c else 0) else (if j < 93 then (if j = 26 then 0x80001b7f7d884f338daeb0fd89256e1d13b else 0) else (if j = 93 then 0x80001909965658198eeaa36e67417f5b5d2 else 0))) else (if j < 233 then (if j = 208 then 0x80001ab9706127ca614aae29c6ce2f6b51d else 0) else (if j < 309 then (if j = 233 then 0x803dc0744ebc275af773a4693d508e006f9 else 0) else (if j = 309 then 0x80001e8a70470b562e92e0ee8600f443614 else 0)))) else (if j < 386 then (if j < 332 then (if j = 324 then 0x80001a73a48b5821c9a0a03a88e9802e565 else 0) else (if j < 379 then (if j = 332 then 0x803ffc34b561783505f6d663c7630c388a5 else 0) else (if j = 379 then 0x803f5d75750075195187cc5db80339360e3 else 0))) else (if j < 401 then (if j < 397 then (if j = 386 then 0x800017252da497cada4789af67157f7bdb0 else 0) else (if j = 397 then 0x80001842bf63587acd6a8f24b971a2639ec else 0)) else (if j < 405 then (if j = 401 then 0x8031990001caab174e11826c8b89565a98e else 0) else (if j = 405 then 0x8000164a33cbe720a272bb2928ee483ad14 else 0)))))

private theorem window0 : allNat 16 (fun k => tests 305 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 305 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 305 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 305 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 305 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 305 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 305 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 305 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 305 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 305 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 305 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 305 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 305 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 305 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 305 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 305 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 305 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 305 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 305 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 305 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 305 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 305 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 305 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 305 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 305 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 305 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 305 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 305 306 := singleton ⟨o, u, all_pairs⟩

end Source305

theorem span305 : Span 305 306 := Source305.checked

#print axioms span305
run_cmd do
  for ax in ← Lean.collectAxioms ``span305 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
