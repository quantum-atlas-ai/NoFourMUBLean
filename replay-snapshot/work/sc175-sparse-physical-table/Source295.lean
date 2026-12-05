import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source295

private def o (j : Nat) : Nat :=
  (if j < 397 then (if j = 326 then 0x9d3ff4bf949a9b983d0a8f2e2a0155890ea else 0) else (if j = 397 then 0xc62a879a8779142f28a3985d2a8b85005a5 else 0))

private def u (j : Nat) : Nat :=
  (if j < 375 then (if j < 326 then (if j < 283 then (if j = 66 then 0x8000197b809ed522f9968cb76b4d9c38d06 else 0) else (if j = 283 then 0x80001525aa97ea49e9915a64abda647b106 else 0)) else (if j < 340 then (if j = 326 then 0x80001b72958095f4ddf785e88b8ded53942 else 0) else (if j < 342 then (if j = 340 then 0x80001679625d21fbaa835a623ba2517f53e else 0) else (if j = 342 then 0x8000152a6af8a7a56c945ce77f3e675887d else 0)))) else (if j < 398 then (if j < 392 then (if j = 375 then 0x803ffc98783b3996ae32d4e1e83b1438c8a else 0) else (if j = 392 then 0x80001a45db63ddc63e9a78e35725c8971fc else 0)) else (if j < 404 then (if j = 398 then 0x803ffe3449ae13e92de9d33498192b5bccb else 0) else (if j < 407 then (if j = 404 then 0x803dee39c14984ad0200ffdcd6990f57622 else 0) else (if j = 407 then 0x803c9b7514fc2217f4015a6b0e89916b907 else 0)))))

private theorem window0 : allNat 16 (fun k => tests 295 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 295 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 295 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 295 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 295 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 295 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 295 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 295 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 295 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 295 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 295 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 295 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 295 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 295 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 295 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 295 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 295 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 295 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 295 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 295 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 295 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 295 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 295 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 295 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 295 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 295 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 295 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 295 296 := singleton ⟨o, u, all_pairs⟩

end Source295

theorem span295 : Span 295 296 := Source295.checked

#print axioms span295
run_cmd do
  for ax in ← Lean.collectAxioms ``span295 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
