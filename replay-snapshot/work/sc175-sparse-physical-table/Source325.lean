import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source325

private def o (j : Nat) : Nat :=
  (if j < 197 then (if j < 100 then (if j < 22 then (if j < 6 then (if j = 4 then 0xaac15570deffca7e758451da7e6120f288f else 0) else (if j < 12 then (if j = 6 then 0x77fff6cb8f327c936d511f7e34b3735ed86 else 0) else (if j = 12 then 0x757ff66f8338b884396a3076e5ab826315a else 0))) else (if j < 80 then (if j < 62 then (if j = 22 then 0xf2faee6cbe4855eed174ffd5f4e525e2cb8 else 0) else (if j = 62 then 0x79fff473a65152a41bc93af6c3b55470ba6 else 0)) else (if j < 91 then (if j = 80 then 0x8340f648a6e5cf2d8ddc3ed26e810effd31 else 0) else (if j = 91 then 0x3d4887c401ecba02063b2bdaee6b8469cdf else 0)))) else (if j < 145 then (if j < 111 then (if j < 105 then (if j = 100 then 0xaa42e664d7ffd1add90149a11df8fbe28c5 else 0) else (if j = 105 then 0xd13c258bea2c935eed112ffaa614fdffd16 else 0)) else (if j < 118 then (if j = 111 then 0x8900b5f054ffd3ce09733dd51f6cc0fa134 else 0) else (if j = 118 then 0x7abff807863537731169497c6523a63f52a else 0))) else (if j < 184 then (if j < 158 then (if j = 145 then 0x83ff171f9346bdb16158447ff3b7bc44934 else 0) else (if j = 158 then 0xe7fffee8f0345d0f00f6f48ff680cef48f0 else 0)) else (if j < 193 then (if j = 184 then 0xdeb854d3a531913fa1654c7ff48509e4914 else 0) else (if j = 193 then 0x7ebff5c76214d98593de336f03d155b1336 else 0))))) else (if j < 270 then (if j < 225 then (if j < 211 then (if j < 203 then (if j = 197 then 0xed3b14abff44470fa96c57fe22e90ffe8fc else 0) else (if j = 203 then 0xa90505aca7ffd0bdbd7555da0dd8e1f98cc else 0)) else (if j < 222 then (if j = 211 then 0xcafa661fa02ed30f551939bff504fddcd6a else 0) else (if j = 222 then 0xd3b5053fcf494ecdad675473052d2bffd0a else 0))) else (if j < 261 then (if j < 259 then (if j = 225 then 0x717fb8975f28b7f3d56633fff55756399a0 else 0) else (if j = 259 then 0xe2bd4dace23e9ecf50f8ffcdd4c52ee8126 else 0)) else (if j < 265 then (if j = 261 then 0x847ff4b7786155f4236f45fa24a95556f6e else 0) else (if j = 265 then 0x94801680dbed8f1df16240dafe012beb0f7 else 0)))) else (if j < 312 then (if j < 291 then (if j < 275 then (if j = 270 then 0x843ff5eb854a3ac2d17940fa042f9f6192d else 0) else (if j = 275 then 0xedf5aebca04b591e8153e95355b50affcb0 else 0)) else (if j < 304 then (if j = 291 then 0x713ff63f85389623dfb12f34350d3674bb4 else 0) else (if j = 304 then 0x7d3c687f633177a3057e427ff517583f55e else 0))) else (if j < 364 then (if j < 330 then (if j = 312 then 0x87fff40f8c5ed333efc83e7d6345895ff58 else 0) else (if j = 330 then 0xd939f55ff9418d2ecd263f3b049942ffced else 0)) else (if j < 381 then (if j = 364 then 0xd8fa64e3f73a906f750446bd3430cfffd39 else 0) else (if j = 381 then 0x7ffff4eb9639d40463f22f386309798bf53 else 0))))))

private def u (j : Nat) : Nat :=
  (if j < 381 then (if j < 203 then (if j = 105 then 0x800019757b7ce227da1d6c9cd9fe516ae06 else 0) else (if j = 203 then 0x800016ce266b25589202691fd8ca336da44 else 0)) else (if j < 395 then (if j = 381 then 0x80001a52069fdd67194b70dd7af6286ddca else 0) else (if j < 407 then (if j = 395 then 0x800016393c98286696ac549d19ee7774a19 else 0) else (if j = 407 then 0x80376945d8c3612ae0016c6806b5a877a9c else 0))))

private theorem window0 : allNat 16 (fun k => tests 325 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 325 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 325 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 325 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 325 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 325 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 325 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 325 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 325 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 325 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 325 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 325 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 325 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 325 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 325 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 325 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 325 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 325 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 325 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 325 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 325 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 325 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 325 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 325 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 325 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 325 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 325 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 325 326 := singleton ⟨o, u, all_pairs⟩

end Source325

theorem span325 : Span 325 326 := Source325.checked

#print axioms span325
run_cmd do
  for ax in ← Lean.collectAxioms ``span325 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
