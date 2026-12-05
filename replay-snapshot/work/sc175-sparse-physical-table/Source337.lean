import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source337

private def o (j : Nat) : Nat :=
  (if j < 168 then (if j < 80 then (if j < 45 then (if j < 6 then (if j = 4 then 0x152fd571163ffff37bb166d242bf8551bc7 else 0) else (if j < 12 then (if j = 6 then 0x3633ebed6f417ff4b964f80f4537265e141 else 0) else (if j = 12 then 0x3ab51c293a4cbff42981f7d4d5473456cf3 else 0))) else (if j < 70 then (if j = 45 then 0x6442153f9b2f7d55a51b4c76f557ff26174 else 0) else (if j < 71 then (if j = 70 then 0x6842160784283ff4f12062b8d6539722535 else 0) else (if j = 71 then 0x4bc24637cf393ff360e872b9c4dfae0f978 else 0)))) else (if j < 111 then (if j < 100 then (if j = 80 then 0x15b45641561bfff377d08191f1af955bb6d else 0) else (if j < 105 then (if j = 100 then 0x16f28534f8513fb2b7cf5595b1d3ff5079c else 0) else (if j = 105 then 0x8dbffd2dfe5bc36ef556fd5235912ee94b1 else 0))) else (if j < 118 then (if j = 111 then 0x1c7156890c347ff2b3d6819600bfb35bf4a else 0) else (if j < 145 then (if j = 118 then 0x2a75ed01523dfff48159ec92655f9547d1d else 0) else (if j = 145 then 0x2736ed994f357ff4c147e20da427d653971 else 0))))) else (if j < 265 then (if j < 222 then (if j < 172 then (if j = 168 then 0x86bffd1d0cf2c945ade3ec8dde258e5fcdb else 0) else (if j < 203 then (if j = 172 then 0x84c0140f9e413f05012c437d948fde41912 else 0) else (if j = 203 then 0xaec262cfb2bfff373f084d5010bbd46f83 else 0))) else (if j < 224 then (if j = 222 then 0x98fffd81cb63808e5da7e11793d165fb8bd else 0) else (if j < 225 then (if j = 224 then 0x77fffda54dfc8426218eeacafed9b94cd04 else 0) else (if j = 225 then 0x2eb1db857e42fff55941f750a6530d4b54b else 0)))) else (if j < 292 then (if j < 270 then (if j = 265 then 0x2076e52d2d50bff2ef8c4f126327c05bba7 else 0) else (if j < 288 then (if j = 270 then 0x37789cd12e4a7ff43569ed53d417805c118 else 0) else (if j = 288 then 0x49039643b9297ff429096c3535e3db0c579 else 0))) else (if j < 304 then (if j = 292 then 0x5f411613a53afff2d9377e3a7573821dd0d else 0) else (if j < 322 then (if j = 304 then 0x27344ced9228fff4f156eccbe6136f4c969 else 0) else (if j = 322 then 0x5bc1e533b6317ff48d166d3a84e7d11e123 else 0))))))

private def u (j : Nat) : Nat :=
  (if j < 373 then (if j < 265 then (if j = 225 then 0x800018862580d32a3df731a3882e8a8824c else 0) else (if j < 327 then (if j = 265 then 0x800019d2357d1ae7e9bb5ee2391a3b849cf else 0) else (if j = 327 then 0x803e9a33ef73d644992c67fff69dbb73134 else 0))) else (if j < 379 then (if j = 373 then 0x8000160e8f5e6439a5ca4e66763e718fe21 else 0) else (if j < 389 then (if j = 379 then 0x803ff59281557b18b4e932e813efbd95da6 else 0) else (if j = 389 then 0x80001d69a3571be57a8b5d61d9eea255df9 else 0))))

private theorem window0 : allNat 16 (fun k => tests 337 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 337 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 337 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 337 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 337 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 337 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 337 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 337 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 337 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 337 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 337 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 337 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 337 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 337 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 337 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 337 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 337 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 337 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 337 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 337 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 337 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 337 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 337 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 337 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 337 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 337 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 337 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 337 338 := singleton ⟨o, u, all_pairs⟩

end Source337

theorem span337 : Span 337 338 := Source337.checked

#print axioms span337
run_cmd do
  for ax in ← Lean.collectAxioms ``span337 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
