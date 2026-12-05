import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source332

private def o (j : Nat) : Nat :=
  (if j = 403 then 0x71d145e3e4cdcdf0068d8af4fa8d7b291c3 else 0)

private def u (j : Nat) : Nat :=
  (if j < 314 then (if j < 115 then (if j < 88 then (if j < 40 then (if j = 19 then 0x803ff8e35d1eca3d49fb2f72889dffbf8f8 else 0) else (if j = 40 then 0x803ff4f560c45745937a6610deb99b34b40 else 0)) else (if j < 92 then (if j = 88 then 0x803ff44cbcd49d77573370d72ea56a1a34f else 0) else (if j < 95 then (if j = 92 then 0x803ffc889e19f5c95628dd9a89a374020fe else 0) else (if j = 95 then 0x803ffcf89f4c773685dddb572847681d135 else 0)))) else (if j < 220 then (if j < 154 then (if j = 115 then 0x803ff2ad46d7d907cf2d75152e398c1b752 else 0) else (if j < 212 then (if j = 154 then 0x803ffdd4ab3c327761f1d2d7d8a7a112525 else 0) else (if j = 212 then 0x803ff5856ade56e4d7195ed21dfdb93435c else 0))) else (if j < 239 then (if j = 220 then 0x803ff228b9bfa0892f6b81d8fed93812733 else 0) else (if j < 305 then (if j = 239 then 0x803ff79b203087ee5a2438355819f8b44fb else 0) else (if j = 305 then 0x803ffd663c7630c388a5c34b561783505f6 else 0))))) else (if j < 350 then (if j < 319 then (if j < 315 then (if j = 314 then 0x800016663f9022187da862e3e92a3386da0 else 0) else (if j < 317 then (if j = 315 then 0x803ffe24eb39f00761cdc4d838078c25549 else 0) else (if j = 317 then 0x80001565b2972279be0364145b3a366e26f else 0))) else (if j < 326 then (if j = 319 then 0x803ffcf4d41932c94a0cd099c977700bd26 else 0) else (if j < 340 then (if j = 326 then 0x803ff8f661c40702973d4247ce3e2b5f745 else 0) else (if j = 340 then 0x803ff6871e35d27ef98543f62791b3ab14c else 0)))) else (if j < 394 then (if j < 372 then (if j = 350 then 0x803ff14cc0c2a3d9734985da6e592212f41 else 0) else (if j < 380 then (if j = 372 then 0x800015655e7aa7f96a8653d49a925578a8e else 0) else (if j = 380 then 0x80001746076a21a94a149ed937ee715da10 else 0))) else (if j < 396 then (if j = 394 then 0x803ff55f1931f519dd025c989bb3e531d6b else 0) else (if j < 406 then (if j = 396 then 0x800019e6629d9145a2329460da715a47a8e else 0) else (if j = 406 then 0x803ab66153bcc01e668a5596083ad5d5912 else 0))))))

private theorem window0 : allNat 16 (fun k => tests 332 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 332 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 332 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 332 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 332 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 332 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 332 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 332 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 332 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 332 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 332 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 332 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 332 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 332 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 332 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 332 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 332 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 332 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 332 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 332 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 332 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 332 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 332 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 332 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 332 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 332 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 332 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 332 333 := singleton ⟨o, u, all_pairs⟩

end Source332

theorem span332 : Span 332 333 := Source332.checked

#print axioms span332
run_cmd do
  for ax in ← Lean.collectAxioms ``span332 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
