import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source199

private def o (j : Nat) : Nat :=
  0

private def u (j : Nat) : Nat :=
  (if j < 276 then (if j < 165 then (if j < 27 then (if j = 5 then 0x80001a2e3b51528832c1a12f18092f4be2a else 0) else (if j < 56 then (if j = 27 then 0x8000167233b26b56611b95acb97dd442da0 else 0) else (if j = 56 then 0x80001665d187e9d9917789abd90dd4539b8 else 0))) else (if j < 233 then (if j < 222 then (if j = 165 then 0x800018a1c84e987a1ec8992c47a54f5ce2e else 0) else (if j = 222 then 0x800017316faa92aa924c77683a1d416763a else 0)) else (if j < 255 then (if j = 233 then 0x803ffb7c9f183ad98614ef62c8d2dd080e6 else 0) else (if j = 255 then 0x800015223649ae696a1daf6346e1f35bdf5 else 0)))) else (if j < 327 then (if j < 286 then (if j = 276 then 0x803d92ac34c3e53a133ba26c3d105700718 else 0) else (if j < 294 then (if j = 286 then 0x80001f2a6d4f8a45668df2ac4680923ba53 else 0) else (if j = 294 then 0x800019f7919cd6f2b563a5fe09a93215199 else 0))) else (if j < 401 then (if j < 342 then (if j = 327 then 0x80001cf328ac4780266ab82d9ad4781ee9e else 0) else (if j = 342 then 0x803ffaf1a48fb973d4d7db1f2746ed2e52b else 0)) else (if j < 407 then (if j = 401 then 0x803d1005a875a20affa2cfa186015a26b35 else 0) else (if j = 407 then 0x8029c81707a75b1a940198a3a611ca6de5f else 0)))))

private theorem window0 : allNat 16 (fun k => tests 199 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 199 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 199 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 199 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 199 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 199 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 199 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 199 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 199 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 199 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 199 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 199 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 199 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 199 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 199 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 199 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 199 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 199 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 199 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 199 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 199 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 199 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 199 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 199 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 199 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 199 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 199 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 199 200 := singleton ⟨o, u, all_pairs⟩

end Source199

theorem span199 : Span 199 200 := Source199.checked

#print axioms span199
run_cmd do
  for ax in ← Lean.collectAxioms ``span199 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
