import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source303

private def o (j : Nat) : Nat :=
  (if j = 397 then 0xbedeb60af78e92af7c4496df4ad7c200539 else 0)

private def u (j : Nat) : Nat :=
  (if j < 392 then (if j < 375 then (if j < 368 then (if j = 102 then 0x80001e1a3f5dc9b6369cd565c6c0db59a5e else 0) else (if j = 368 then 0x803ff2f8a8b59b29bfa37c990dd90334334 else 0)) else (if j < 385 then (if j = 375 then 0x803ffbb8bd4abd6589f4e1d806aeec49d3b else 0) else (if j = 385 then 0x803f20060be00c07d7bf7b991cc5313ef25 else 0))) else (if j < 404 then (if j < 398 then (if j = 392 then 0x80001d19d72ad5368b4396a5b48d21a5672 else 0) else (if j = 398 then 0x803d7ffcdcb812ba5484ed2d05b4f45dda4 else 0)) else (if j < 407 then (if j = 404 then 0x803cfd660e4d001e85c2f818b641184dab6 else 0) else (if j = 407 then 0x80357a4d50dba738f00176a9abe1726cd6f else 0))))

private theorem window0 : allNat 16 (fun k => tests 303 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 303 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 303 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 303 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 303 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 303 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 303 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 303 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 303 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 303 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 303 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 303 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 303 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 303 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 303 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 303 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 303 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 303 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 303 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 303 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 303 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 303 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 303 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 303 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 303 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 303 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 303 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 303 304 := singleton ⟨o, u, all_pairs⟩

end Source303

theorem span303 : Span 303 304 := Source303.checked

#print axioms span303
run_cmd do
  for ax in ← Lean.collectAxioms ``span303 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
