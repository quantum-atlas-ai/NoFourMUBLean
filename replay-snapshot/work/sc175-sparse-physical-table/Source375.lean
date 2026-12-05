import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source375

private def o (j : Nat) : Nat :=
  (if j = 385 then 0x8a200523658d401873015f936752859e67b else 0)

private def u (j : Nat) : Nat :=
  (if j < 299 then (if j < 170 then (if j < 110 then (if j < 53 then (if j = 38 then 0x803ff6b19ed68fd4bf3042874c9a7557789 else 0) else (if j < 76 then (if j = 53 then 0x803ffdee3377af93c48abdc323e7f465655 else 0) else (if j = 76 then 0x803ffd1e106ef523a8b2cd42d42bd261a3c else 0))) else (if j < 114 then (if j = 110 then 0x803ff347556b996e39085bef4405d4c1dc1 else 0) else (if j < 164 then (if j = 114 then 0x803ff52bc26515abe50d4f28652dffd8193 else 0) else (if j = 164 then 0x803e1e8db06dacb46911b448b46fff5be1a else 0)))) else (if j < 273 then (if j < 197 then (if j = 170 then 0x803ff75628ce8813df513b41ccfe9e66f7f else 0) else (if j < 231 then (if j = 197 then 0x8000180209825be6c67e705bd7169e7ee24 else 0) else (if j = 231 then 0x80001716978d1718edc47a9407f63e6f2df else 0))) else (if j < 281 then (if j < 274 then (if j = 273 then 0x803ff6c5c5e34c8443243b04ec8a895afb0 else 0) else (if j = 274 then 0x803ff689ced4cac4db5b3c42fd6e9d5778c else 0)) else (if j < 295 then (if j = 281 then 0x803ff61fa34996ac593144ec55b5f0d6972 else 0) else (if j = 295 then 0x803ffd4e1e83b1438c8ac98783b3996ae32 else 0))))) else (if j < 371 then (if j < 330 then (if j < 303 then (if j = 299 then 0x800016321e8c670991525962a872798fd9d else 0) else (if j < 306 then (if j = 303 then 0x803ffe1d806aeec49d3bbb8bd4abd6589f4 else 0) else (if j = 306 then 0x803ff17f6393a24cd4986fec92f19cc7a02 else 0))) else (if j < 365 then (if j < 333 then (if j = 330 then 0x800019624d6395484a67852435bdc296e1c else 0) else (if j = 333 then 0x80001b54b85ca1795e92988cd5030496235 else 0)) else (if j < 366 then (if j = 365 then 0x803d44268e249e47d7ff8e58c5a1f94fb9c else 0) else (if j = 366 then 0x8000197a2d7e58568a557eda79ce0e58a79 else 0)))) else (if j < 386 then (if j < 374 then (if j = 371 then 0x8000152e85a3a2d649e3541f07d268a91c1 else 0) else (if j < 378 then (if j = 374 then 0x80001a0a2a8bdf075d5d911a182eda6699d else 0) else (if j = 378 then 0x803ffc252be8a542e11e511bbff612549a0 else 0))) else (if j < 395 then (if j < 392 then (if j = 386 then 0x803e9a7ced71e1cffc92605025b5a5fea71 else 0) else (if j = 392 then 0x800d8c8633006b137f1c7bd403b25699f28 else 0)) else (if j < 398 then (if j = 395 then 0x80001865d992e0b79dd09456d76ecf685f8 else 0) else (if j = 398 then 0x803dbca6e462d73bcc01e7caa4bda878efe else 0))))))

private theorem window0 : allNat 16 (fun k => tests 375 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 375 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 375 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 375 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 375 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 375 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 375 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 375 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 375 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 375 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 375 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 375 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 375 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 375 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 375 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 375 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 375 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 375 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 375 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 375 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 375 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 375 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 375 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 375 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 375 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 375 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 375 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 375 376 := singleton ⟨o, u, all_pairs⟩

end Source375

theorem span375 : Span 375 376 := Source375.checked

#print axioms span375
run_cmd do
  for ax in ← Lean.collectAxioms ``span375 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
