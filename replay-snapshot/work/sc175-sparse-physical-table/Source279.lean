import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source279

private def o (j : Nat) : Nat :=
  (if j < 168 then (if j < 83 then (if j < 45 then (if j < 6 then (if j = 4 then 0xf6c63f5493ff934a7ff7813f3cf5c367b9 else 0) else (if j < 12 then (if j = 6 then 0x2033cd71653cbe65a8fdffcdb5134c46d7c else 0) else (if j = 12 then 0x24b56d992247ff84e927ffd4a523633a922 else 0))) else (if j < 71 then (if j < 70 then (if j = 45 then 0x8400b3f757397738d51d30f5152bff3a9b8 else 0) else (if j = 70 then 0x87c014eb4e313a87f90f47b866278534d7b else 0)) else (if j < 80 then (if j = 71 then 0x6e00148f9448f846e0eb57b8e4a3822c5b9 else 0) else (if j = 80 then 0x13b015099823b5a4fbff95152337433ff4c else 0)))) else (if j < 111 then (if j < 100 then (if j = 83 then 0x77fffd491cf08d66dd42ed103da19d48923 else 0) else (if j < 105 then (if j = 100 then 0x17ede4113352b7e407ff68d7a317c639b71 else 0) else (if j = 105 then 0x7ffffd763755482dd121fd538654acdbd23 else 0))) else (if j < 145 then (if j < 118 then (if j = 111 then 0x1bad65594c3b7793e7ff93d8e2475e43f25 else 0) else (if j = 118 then 0xeb67ebd43307ff598e8f510a51ff324158 else 0)) else (if j < 157 then (if j = 145 then 0x17b49ebd4e34fb962cecdd8c942bff3e1c0 else 0) else (if j = 157 then 0x7cfcdd5d1cffcc65e14ff7cded59815d0f9 else 0))))) else (if j < 225 then (if j < 203 then (if j < 172 then (if j = 168 then 0x83fdfda8e5ffced5d550e2902d59e15d4c9 else 0) else (if j < 180 then (if j = 172 then 0xaac011ab834ff9c881171bfe0403f55c94a else 0) else (if j = 180 then 0x72fffd1166f8cf878c98c9cf8d526541522 else 0))) else (if j < 222 then (if j < 211 then (if j = 203 then 0x15e784f14a35f6b4e7ff9218a2fb593633e else 0) else (if j = 211 then 0x71fffd265658517cb8bcef0f773cddc558b else 0)) else (if j < 224 then (if j = 222 then 0x89bffdedec5c46bd5965df57b480ffef52b else 0) else (if j = 224 then 0x76fc7da129ffccb67d05d98e7d761c4f8fd else 0)))) else (if j < 288 then (if j < 265 then (if j = 225 then 0x16713cf97f383f4678d2ffced657352e991 else 0) else (if j < 270 then (if j = 265 then 0xf34e3a14f4c3a03ebff5ed2d39bd13a7b8 else 0) else (if j = 270 then 0x1a7a4ec105443ff508faf5d25373e73f145 else 0))) else (if j < 304 then (if j < 292 then (if j = 288 then 0x6740151f6b3339776d10543395b7c420dc3 else 0) else (if j = 292 then 0x83001427664c79e65d2b607ab51b523c14c else 0)) else (if j < 322 then (if j = 304 then 0x6351f1192113ff63cd7f60755bbe72c9ac else 0) else (if j = 322 then 0x7c80132b90427ae77114507a946fc737558 else 0))))))

private def u (j : Nat) : Nat :=
  (if j < 373 then (if j < 270 then (if j = 235 then 0x80001b3d3576adb47a2875959b5e1641ade else 0) else (if j < 330 then (if j = 270 then 0x80001599cfafdd96729663de1aa1bd63e9c else 0) else (if j = 330 then 0x800016f62c9a5686ca94646139aa2355a78 else 0))) else (if j < 397 then (if j < 385 then (if j = 373 then 0x800016b2cc53dd0922216be1f7c9ca79a90 else 0) else (if j = 385 then 0x8000150a9b80526876e0785c0696258c263 else 0)) else (if j < 403 then (if j = 397 then 0x803ff38b58511f1cbd62b45e5b91ff1e9ec else 0) else (if j = 403 then 0x80001797019c5bf2de3461a678be1e63a38 else 0))))

private theorem window0 : allNat 16 (fun k => tests 279 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 279 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 279 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 279 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 279 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 279 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 279 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 279 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 279 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 279 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 279 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 279 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 279 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 279 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 279 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 279 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 279 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 279 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 279 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 279 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 279 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 279 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 279 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 279 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 279 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 279 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 279 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 279 280 := singleton ⟨o, u, all_pairs⟩

end Source279

theorem span279 : Span 279 280 := Source279.checked

#print axioms span279
run_cmd do
  for ax in ← Lean.collectAxioms ``span279 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
