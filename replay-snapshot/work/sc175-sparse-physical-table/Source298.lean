import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source298

private def o (j : Nat) : Nat :=
  0

private def u (j : Nat) : Nat :=
  (if j < 377 then (if j < 273 then (if j < 228 then (if j = 76 then 0x8000150a71d8a7d614e8626a8dda5d42cf0 else 0) else (if j < 260 then (if j = 228 then 0x80001431bf872a9b19aa68eb8b56355314f else 0) else (if j = 260 then 0x8000166da26162fb0e4b6fe96ab60f57591 else 0))) else (if j < 316 then (if j = 273 then 0x8000193b7da718839d2a9338da91911f974 else 0) else (if j < 370 then (if j = 316 then 0x800019b3a49658027d7892b8a9d99329d7d else 0) else (if j = 370 then 0x803ffd18d738b748756fcda1b8eb34188e0 else 0)))) else (if j < 398 then (if j < 392 then (if j = 377 then 0x8000156a95949e67e5df91691a161e44576 else 0) else (if j < 397 then (if j = 392 then 0x803c97f39c4898a1875c8ebff791b03e13c else 0) else (if j = 397 then 0x80001866f6998e99115e98a138d54253ac6 else 0))) else (if j < 401 then (if j = 398 then 0x80058a12c59fa3e7e8018da55a86c54090e else 0) else (if j < 403 then (if j = 401 then 0x803903f4deffd5dba5e06ce13f461c42543 else 0) else (if j = 403 then 0x803908dbff5fa291c9b267f77b0d7a415a8 else 0)))))

private theorem window0 : allNat 16 (fun k => tests 298 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 298 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 298 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 298 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 298 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 298 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 298 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 298 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 298 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 298 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 298 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 298 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 298 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 298 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 298 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 298 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 298 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 298 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 298 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 298 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 298 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 298 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 298 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 298 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 298 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 298 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 298 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 298 299 := singleton ⟨o, u, all_pairs⟩

end Source298

theorem span298 : Span 298 299 := Source298.checked

#print axioms span298
run_cmd do
  for ax in ← Lean.collectAxioms ``span298 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
