import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source233

private def o (j : Nat) : Nat :=
  0

private def u (j : Nat) : Nat :=
  (if j < 306 then (if j < 195 then (if j < 93 then (if j < 56 then (if j = 13 then 0x800016feb6a8e09679425a1976926bb960d else 0) else (if j = 56 then 0x8000f500875f2bced64c4b88b4bea5ffe74 else 0)) else (if j < 110 then (if j = 93 then 0x80001678c456a35d96a94d8d557e85e9e6a else 0) else (if j = 110 then 0x800012e55d7ef5db39c42d5427ef70ba5b4 else 0))) else (if j < 234 then (if j < 199 then (if j = 195 then 0x800015f8cf59286dba5b4f0b452295f0e6f else 0) else (if j = 199 then 0x803ffef62c8d2dd080e6b7c9f183ad98614 else 0)) else (if j < 255 then (if j = 234 then 0x8000156a30b828b7e1134c1667268dbf617 else 0) else (if j < 305 then (if j = 255 then 0x800016ba206f2937b1f88edce6065982e11 else 0) else (if j = 305 then 0x803dca4693d508e006f90744ebc275af773 else 0))))) else (if j < 397 then (if j < 370 then (if j < 310 then (if j = 306 then 0x800012718c94f91a11702b93781f81b7db2 else 0) else (if j = 310 then 0x800015849165a8ae66574f4bb4fa8df466b else 0)) else (if j < 393 then (if j = 370 then 0x803ffe85855670d5b906c18d02ab68879f9 else 0) else (if j = 393 then 0x803a9dcd5a43f51006d236169641e8c632f else 0))) else (if j < 400 then (if j < 398 then (if j = 397 then 0x800015b22c8ea51c00dd62d7671e2fa0289 else 0) else (if j = 398 then 0x80001a261879994af5277659f6fab78c9e0 else 0)) else (if j < 401 then (if j = 400 then 0x803ff46228ded3264a82278acbda209075e else 0) else (if j < 403 then (if j = 401 then 0x803ff4b9c2f246caa2325e8fdd42f976965 else 0) else (if j = 403 then 0x803ffc87f34222b0f97a3b3a6b1a034f568 else 0))))))

private theorem window0 : allNat 16 (fun k => tests 233 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 233 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 233 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 233 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 233 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 233 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 233 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 233 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 233 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 233 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 233 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 233 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 233 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 233 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 233 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 233 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 233 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 233 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 233 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 233 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 233 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 233 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 233 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 233 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 233 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 233 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 233 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 233 234 := singleton ⟨o, u, all_pairs⟩

end Source233

theorem span233 : Span 233 234 := Source233.checked

#print axioms span233
run_cmd do
  for ax in ← Lean.collectAxioms ``span233 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
