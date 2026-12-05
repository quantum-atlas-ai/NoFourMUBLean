import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source324

private def o (j : Nat) : Nat :=
  (if j < 386 then (if j = 331 then 0x4a4d3b16184c001d0eb0de16b5194f3ab9d else 0) else (if j < 404 then (if j = 386 then 0xc3ef66d97699bff718aafa5f504bad271c7 else 0) else (if j = 404 then 0x73e0faea8f51801f35a3c2e7b711563129d else 0)))

private def u (j : Nat) : Nat :=
  (if j < 316 then (if j < 255 then (if j < 93 then (if j < 76 then (if j = 41 then 0x80001e0673590a86466feca975d4f63a263 else 0) else (if j = 76 then 0x803ff163398e64fdb47a9abcd298b89bdfb else 0)) else (if j < 110 then (if j = 93 then 0x803dbc3c892c3368a65af22187e31100515 else 0) else (if j < 162 then (if j = 110 then 0x8038c1dce0b8a3ca030bac64cbe50100708 else 0) else (if j = 162 then 0x8000169df49366e8e171836917860d70db2 else 0)))) else (if j < 305 then (if j < 258 then (if j = 255 then 0x803ff2d573943e7356cc5699357fb08e5cc else 0) else (if j = 258 then 0x80001851b87aded85a46a69f874a69559de else 0)) else (if j < 306 then (if j = 305 then 0x80001a03a88e9802e565a73a48b5821c9a0 else 0) else (if j < 310 then (if j = 306 then 0x8038e1e90cc8e1796ae6aaa3fb751800721 else 0) else (if j = 310 then 0x803ffba0873db8f7aa23fa6047a2f80950e else 0))))) else (if j < 382 then (if j < 329 then (if j < 326 then (if j = 316 then 0x803ffcc60d7132c348ffd5982653533995c else 0) else (if j = 326 then 0x80001ec67e59cb85964ced2915b8f83fe56 else 0)) else (if j < 348 then (if j = 329 then 0x803bf2a4fcc7df187b2ea2a28c650300732 else 0) else (if j < 357 then (if j = 348 then 0x8000177ddc37acc99e33b61aa5a63f6ca23 else 0) else (if j = 357 then 0x803ff21f15835cae5cf781bab2e909b01cc else 0)))) else (if j < 393 then (if j < 383 then (if j = 382 then 0x803ffbc55547b7f5b9afd8d96763133f51f else 0) else (if j < 389 then (if j = 383 then 0x803ff244e2c8dc48a37f935fcd58fe0db2d else 0) else (if j = 389 then 0x803ff564b7b9db66eb99885fad151d1f307 else 0))) else (if j < 397 then (if j = 393 then 0x80001b8e828898329e4f96a75afd213a268 else 0) else (if j < 406 then (if j = 397 then 0x803be4ea14fd178b8c6267dadffe2b4b15f else 0) else (if j = 406 then 0x8006e9ea06d0401d8cdbae261a0d7363563 else 0))))))

private theorem window0 : allNat 16 (fun k => tests 324 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 324 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 324 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 324 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 324 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 324 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 324 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 324 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 324 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 324 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 324 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 324 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 324 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 324 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 324 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 324 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 324 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 324 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 324 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 324 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 324 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 324 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 324 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 324 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 324 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 324 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 324 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 324 325 := singleton ⟨o, u, all_pairs⟩

end Source324

theorem span324 : Span 324 325 := Source324.checked

#print axioms span324
run_cmd do
  for ax in ← Lean.collectAxioms ``span324 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
