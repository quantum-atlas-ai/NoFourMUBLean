import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source383

private def o (j : Nat) : Nat :=
  0

private def u (j : Nat) : Nat :=
  (if j < 367 then (if j < 330 then (if j < 324 then (if j = 226 then 0x80001668bb59e36df293594d84de2aeb6b4 else 0) else (if j = 324 then 0x803ff935fcd58fe0db2d244e2c8dc48a37f else 0)) else (if j < 345 then (if j = 330 then 0x800016c6599ada676a0a64a1e6c9b7b8606 else 0) else (if j < 358 then (if j = 345 then 0x803ff5bf9e5c94eb994d5d2d94350cf5dc2 else 0) else (if j = 358 then 0x800018069865956a31ee751694b234b4692 else 0)))) else (if j < 393 then (if j < 368 then (if j = 367 then 0x803ffdb17671748460f9d30dc15f1091a2a else 0) else (if j < 386 then (if j = 368 then 0x803ffc70fb36f218cdbbd9d3c2eec8789f8 else 0) else (if j = 386 then 0x803f9440b7ca8f5fee1e6014341a6effdcb else 0))) else (if j < 394 then (if j = 393 then 0x80001630e7922e79620649d3997e4492eb2 else 0) else (if j < 403 then (if j = 394 then 0x800018fa8c80182841a3829c86c260895f9 else 0) else (if j = 403 then 0x800015cac2a1df15f5d6556337a20ab01c6 else 0)))))

private theorem window0 : allNat 16 (fun k => tests 383 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 383 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 383 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 383 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 383 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 383 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 383 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 383 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 383 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 383 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 383 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 383 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 383 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 383 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 383 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 383 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 383 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 383 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 383 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 383 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 383 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 383 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 383 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 383 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 383 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 383 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 383 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 383 384 := singleton ⟨o, u, all_pairs⟩

end Source383

theorem span383 : Span 383 384 := Source383.checked

#print axioms span383
run_cmd do
  for ax in ← Lean.collectAxioms ``span383 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
