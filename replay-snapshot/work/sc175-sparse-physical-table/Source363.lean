import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source363

private def o (j : Nat) : Nat :=
  (if j < 196 then (if j < 131 then (if j < 79 then (if j < 29 then (if j = 11 then 0xb3c1e68053ffd20dd97845975edcc1f6923 else 0) else (if j < 42 then (if j = 29 then 0x9643e467ff4bd2fc298053f174e16bf8d13 else 0) else (if j = 42 then 0xa942c57fff3bd68ca12343f594e908f3d87 else 0))) else (if j < 113 then (if j < 85 then (if j = 79 then 0x9480146bc43852b537ca47f7b2e54176792 else 0) else (if j = 85 then 0x9c81e73cd0ffd35cf4f158a3ecc4d7da4f0 else 0)) else (if j < 116 then (if j = 113 then 0x5ae061fe6397d63390a393ff433eb4311a else 0) else (if j = 116 then 0x197633bbec2ebea5dd0b0079a633727b57a else 0)))) else (if j < 139 then (if j < 134 then (if j < 132 then (if j = 131 then 0xa1c1a4d3af2151361bff3db3a1e57896386 else 0) else (if j = 132 then 0x814064d3ff3dd28d61573a7954e555f1d2d else 0)) else (if j < 135 then (if j = 134 then 0x938014dbdc49922d614e4cbae39558e2d59 else 0) else (if j = 135 then 0xbac015f881f18c1df9fc4290cf7502f9526 else 0))) else (if j < 161 then (if j < 156 then (if j = 139 then 0x7fc103cfcb528b4513ff41fc018d9c68f96 else 0) else (if j = 156 then 0xf6ee5e3d62bbf257cb3007d659b7760dc8 else 0)) else (if j < 189 then (if j = 161 then 0xf7553bfff39bff46d1217bde437c974d1b else 0) else (if j = 189 then 0x86801327d95f0cc52fcc5338c24d7958bba else 0))))) else (if j < 280 then (if j < 248 then (if j < 209 then (if j = 196 then 0x898015abd837951dcd1d343d14bd26e018a else 0) else (if j < 217 then (if j = 209 then 0x87275f3ff267d3544c8133a261fc250988 else 0) else (if j = 217 then 0xf4f8efb096539d9e54c2e8521640c4ffceb else 0))) else (if j < 264 then (if j < 253 then (if j = 248 then 0xb841166cc3f408bdb1dc5c55ed2926ffcc3 else 0) else (if j = 253 then 0x9d40137fd4388f25fff956b5811d9280375 else 0)) else (if j < 269 then (if j = 264 then 0xa607051fff45d65b7d5f4f6d45c938fdd4d else 0) else (if j = 269 then 0x930275cfff3cd69c1d2b3532664124f657a else 0)))) else (if j < 355 then (if j < 328 then (if j < 282 then (if j = 280 then 0xa4c43557ff53928c35294df2541d4dfe957 else 0) else (if j = 282 then 0x9eb9727ad363c742ce02fbff4abb035594 else 0)) else (if j < 335 then (if j = 328 then 0xe1b6ff1c2a5edaae1965ffd2143d5fed8bb else 0) else (if j = 335 then 0x1573248fe63a3ff568b7053a248bb776199 else 0))) else (if j < 377 then (if j < 369 then (if j = 355 then 0x6b5727eb15fdf4dcdf173f063b9242d89 else 0) else (if j = 369 then 0x81c01483d8524df407e039b993b14557ff2 else 0)) else (if j < 387 then (if j = 377 then 0xdadf5c3c03bbea40cf4247ff40f935a171 else 0) else (if j = 387 then 0x1133854be3467c53f8f03bb8140bff58d2d else 0))))))

private def u (j : Nat) : Nat :=
  (if j < 264 then (if j < 132 then (if j < 42 then (if j = 29 then 0x800018392b9adb78828669e429023f45683 else 0) else (if j = 42 then 0x80001865569827e7a9c96be29912714b247 else 0)) else (if j < 134 then (if j = 132 then 0x80001955b8789d57227473a218ae364f275 else 0) else (if j < 196 then (if j = 134 then 0x80001709c4a423e57e4e6aa0397e4b54658 else 0) else (if j = 196 then 0x80001905f17ea655aa0573e008e25457e46 else 0)))) else (if j < 354 then (if j < 269 then (if j = 264 then 0x80001914cb94a1598a276be598ce603da6f else 0) else (if j < 296 then (if j = 269 then 0x80001a7d3f72e487a62678e3485e5448e5b else 0) else (if j = 296 then 0x8000140dcf8ded45f2a654a3c8e68c52663 else 0))) else (if j < 401 then (if j = 354 then 0x803ff6522a8e67345281a8e4c52dc188de2 else 0) else (if j < 402 then (if j = 401 then 0x803f6700328b7ff60e5f5cd8d7dbd57615c else 0) else (if j = 402 then 0x800015bb1462877caa5390e485757e8f65d else 0)))))

private theorem window0 : allNat 16 (fun k => tests 363 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 363 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 363 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 363 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 363 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 363 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 363 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 363 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 363 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 363 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 363 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 363 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 363 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 363 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 363 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 363 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 363 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 363 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 363 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 363 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 363 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 363 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 363 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 363 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 363 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 363 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 363 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 363 364 := singleton ⟨o, u, all_pairs⟩

end Source363

theorem span363 : Span 363 364 := Source363.checked

#print axioms span363
run_cmd do
  for ax in ← Lean.collectAxioms ``span363 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
