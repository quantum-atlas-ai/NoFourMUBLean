import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source326

private def o (j : Nat) : Nat :=
  (if j = 295 then 0x633ff8f2e2a0155890ea4bf949a9b983d0a else 0)

private def u (j : Nat) : Nat :=
  (if j < 324 then (if j < 171 then (if j < 75 then (if j < 26 then (if j = 13 then 0x80001cbed17a8e34e9f9e86b15a4a15564e else 0) else (if j = 26 then 0x80023fa28d59c5a59665ffeaa54c734da5c else 0)) else (if j < 123 then (if j = 75 then 0x800016f2a550e4fa2983a6acb53192781dd else 0) else (if j = 123 then 0x80001aef999015434d46b8f95899142d598 else 0))) else (if j < 243 then (if j < 179 then (if j = 171 then 0x8000192369a45b424977b37788651d345b4 else 0) else (if j = 179 then 0x80001d0e7a60ce064650e6ea25c8a854e55 else 0)) else (if j < 295 then (if j = 243 then 0x800016756f826c49a5bdafa8c6e974655f3 else 0) else (if j < 306 then (if j = 295 then 0x8000185e88b8ded53942b72958095f4ddf7 else 0) else (if j = 306 then 0x800015f9ee8d2978b59cb7a666456568227 else 0))))) else (if j < 393 then (if j < 332 then (if j < 331 then (if j = 324 then 0x80001ed2915b8f83fe56ec67e59cb85964c else 0) else (if j = 331 then 0x803ff392f578dc6f44ae84775308bfba210 else 0)) else (if j < 342 then (if j = 332 then 0x803ff4247ce3e2b5f7458f661c40702973d else 0) else (if j = 342 then 0x803ff10332b2a6ccd82294f9f1fc42c4a3b else 0))) else (if j < 402 then (if j < 396 then (if j = 393 then 0x80379b8026aa7ff50d0f92f03c109f545bd else 0) else (if j = 396 then 0x80001b4e2f9e97a7a121ae66e7cd205ae5a else 0)) else (if j < 403 then (if j = 402 then 0x803ff0fb899052bf250485f352c4d9c5e13 else 0) else (if j < 407 then (if j = 403 then 0x80363553ff9e18111e6cbdf295d18055997 else 0) else (if j = 407 then 0x800019febb891ad9b08997a2f8e58a67214 else 0))))))

private theorem window0 : allNat 16 (fun k => tests 326 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 326 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 326 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 326 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 326 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 326 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 326 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 326 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 326 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 326 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 326 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 326 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 326 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 326 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 326 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 326 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 326 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 326 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 326 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 326 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 326 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 326 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 326 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 326 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 326 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 326 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 326 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 326 327 := singleton ⟨o, u, all_pairs⟩

end Source326

theorem span326 : Span 326 327 := Source326.checked

#print axioms span326
run_cmd do
  for ax in ← Lean.collectAxioms ``span326 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
