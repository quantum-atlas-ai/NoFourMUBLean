import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source283

private def o (j : Nat) : Nat :=
  (if j < 116 then (if j < 113 then (if j = 61 then 0x7bf9750f8ed69a148513007b1ff5307cd2e else 0) else (if j = 113 then 0xc884634d3d2f63cdc38700577b6506f16e4 else 0)) else (if j < 146 then (if j = 116 then 0xac8637dcdd461a8bff6c005e6a894acc6fb else 0) else (if j < 209 then (if j = 146 then 0x8939246b61dd9d23e54311b87ffce586d34 else 0) else (if j = 209 then 0xb888a6d8d23a5d6d1b73005e1a58f6e52fd else 0))))

private def u (j : Nat) : Nat :=
  (if j < 365 then (if j < 295 then (if j = 225 then 0x800019b25c68983aed58679ff8ca69a712b else 0) else (if j < 327 then (if j = 295 then 0x800015a64abda647b106525aa97ea49e991 else 0) else (if j = 327 then 0x80001d6dfb88e3d261b27d1fda0dc16e213 else 0))) else (if j < 398 then (if j < 379 then (if j = 365 then 0x800017c9be1e3257eab950180a4e9a8edd8 else 0) else (if j = 379 then 0x803af8a3810055cdc58840af8815bdc7527 else 0)) else (if j < 406 then (if j = 398 then 0x800018857564686d1d0ca75645ea5086a1b else 0) else (if j = 406 then 0x8034ec3d907c401ed5b9511117521fdea3e else 0))))

private theorem window0 : allNat 16 (fun k => tests 283 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 283 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 283 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 283 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 283 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 283 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 283 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 283 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 283 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 283 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 283 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 283 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 283 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 283 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 283 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 283 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 283 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 283 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 283 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 283 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 283 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 283 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 283 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 283 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 283 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 283 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 283 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 283 284 := singleton ⟨o, u, all_pairs⟩

end Source283

theorem span283 : Span 283 284 := Source283.checked

#print axioms span283
run_cmd do
  for ax in ← Lean.collectAxioms ``span283 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
