import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source024

private def o (j : Nat) : Nat :=
  (if j < 173 then (if j < 73 then (if j < 48 then (if j < 15 then (if j = 3 then 0x97994e869fbcfbf05b24b143ffccffccd0 else 0) else (if j < 28 then (if j = 15 then 0x6cc01e050b62568dad18d95ba4f113ddd1c else 0) else (if j = 28 then 0x233cd554c6e048ff0a134b91bea942ffccc else 0))) else (if j < 52 then (if j < 50 then (if j = 48 then 0x807ff3d3aa7c521323884abe03b95e4379d else 0) else (if j = 50 then 0x2ebc33f7ff4dca7f056556bd42f536fb8f0 else 0)) else (if j < 61 then (if j = 52 then 0x16f544b0a0f68cdeade25c165e68feffc94 else 0) else (if j = 61 then 0x817e05ef92413f62b94c3abff3af9f5054b else 0)))) else (if j < 129 then (if j < 98 then (if j < 87 then (if j = 73 then 0x1f77347fff3bd1cea12f4d7a3468f2ff91f else 0) else (if j = 87 then 0x56c01f78f05a515d515fe4dec5f4f6d98a7 else 0)) else (if j < 108 then (if j = 98 then 0x80fff49f8e4bd615436a56b2e3415a7f751 else 0) else (if j = 108 then 0x787ff577812fbd14956f237a554f536c577 else 0))) else (if j < 143 then (if j < 138 then (if j = 129 then 0x88bff45b707f5294733755f8347d894077d else 0) else (if j = 138 then 0x5ac01f30e45d164dad0ed5196608dff84d3 else 0)) else (if j < 146 then (if j = 143 then 0x77fff62fa230fc43717038fe24bb9955d1d else 0) else (if j = 146 then 0x857f540b9d4afff2e57e37fc636b987391b else 0))))) else (if j < 246 then (if j < 219 then (if j < 207 then (if j = 173 then 0x6d401fcc6e57557e814af599545918f18a1 else 0) else (if j < 216 then (if j = 207 then 0x223a34fc66dd8f7e1e684548aff107ffd5f else 0) else (if j = 216 then 0x83bff4ab8d58d2447fa3437902e1a06c35a else 0))) else (if j < 241 then (if j < 232 then (if j = 219 then 0x873ff3b38046bf84556e23f793ff7587167 else 0) else (if j = 232 then 0x2eb854aba845100ef15e53fff3792ed7549 else 0)) else (if j < 244 then (if j = 241 then 0x7d3ff58bad31ffe39946203d7447856d95e else 0) else (if j = 244 then 0x13bc53f7ff2c918ff13f3d7ff50cfefccd8 else 0)))) else (if j < 293 then (if j < 257 then (if j < 255 then (if j = 246 then 0x8afff46b874ffc237d7e45377403b16b915 else 0) else (if j = 255 then 0x8c3ff5ffce3e7e924d3e4c7cf3a7f34c4f3 else 0)) else (if j < 262 then (if j = 257 then 0x79fff4afb75ed4436b85477834192460bb3 else 0) else (if j = 262 then 0x32f82497df4b914d2d7058f2452934ffcfc else 0))) else (if j < 346 then (if j < 343 then (if j = 293 then 0x2b3eb353ff44cbcf817d507e33f15dfc891 else 0) else (if j = 343 then 0x7dc01ea4b659993dd534eb94a4cd34f1cda else 0)) else (if j < 356 then (if j = 346 then 0x7e401e30b86293fda989eedb14015cd9cd2 else 0) else (if j = 356 then 0x2bb3e5b491d9528d262c598eadb908ffd3b else 0))))))

private def u (j : Nat) : Nat :=
  (if j < 372 then (if j < 293 then (if j = 50 then 0x800017a1d496a0d76e02869d98e265681d0 else 0) else (if j < 365 then (if j = 293 then 0x800019019a85dbf6f2948c1db8564f651fe else 0) else (if j = 365 then 0x800018e6242badb5b6ad8960f6a24b64a47 else 0))) else (if j < 393 then (if j < 379 then (if j = 372 then 0x80001951234a2c493a4f9a1ab7ce738e54f else 0) else (if j = 379 then 0x800017db6606e2adacf3642298de4086db6 else 0)) else (if j < 401 then (if j = 393 then 0x803ffad99f4b7752b65d549fabf9bfa0577 else 0) else (if j = 401 then 0x803877b001c66378fa8474abd629ab69a95 else 0))))

private theorem window0 : allNat 16 (fun k => tests 24 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 24 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 24 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 24 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 24 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 24 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 24 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 24 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 24 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 24 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 24 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 24 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 24 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 24 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 24 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 24 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 24 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 24 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 24 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 24 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 24 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 24 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 24 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 24 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 24 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 24 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 24 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 24 25 := singleton ⟨o, u, all_pairs⟩

end Source024

theorem span024 : Span 24 25 := Source024.checked

#print axioms span024
run_cmd do
  for ax in ← Lean.collectAxioms ``span024 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
