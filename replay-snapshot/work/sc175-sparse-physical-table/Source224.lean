import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source224

private def o (j : Nat) : Nat :=
  (if j < 163 then (if j < 97 then (if j < 67 then (if j < 25 then (if j < 2 then (if j = 0 then 0x2736639113ffd395478055524e38ff423f2 else 0) else (if j = 2 then 0x61c01487e4101a55d3a131bc36c8e03ebeb else 0)) else (if j < 31 then (if j = 25 then 0x163526fd481c78857fa151d2046fff313bb else 0) else (if j = 31 then 0x813ff375ceea10ee8cfd63cd3f88e4ec129 else 0))) else (if j < 78 then (if j < 77 then (if j = 67 then 0x66801357963158575f734579a57d3f39fcc else 0) else (if j = 77 then 0x803e2e48ebe95ef520a7f0913ffd0846d09 else 0)) else (if j < 84 then (if j = 78 then 0x7bfff4519fefcf5dcd28530e2e0d30e857d else 0) else (if j = 84 then 0x323c4530a8ffd55413b53bd29fecc45ebaf else 0)))) else (if j < 144 then (if j < 128 then (if j < 99 then (if j = 97 then 0x82fffef0eceed3853517dcd44e8c4556a07 else 0) else (if j = 99 then 0x79bff4f923e4138e454662cb8dc50bd0201 else 0)) else (if j < 136 then (if j = 128 then 0x3437a4f8f1fc1514ef564355ad011451bff else 0) else (if j = 136 then 0x807ff49d61f1540e54de49106eb4d8f1d89 else 0))) else (if j < 155 then (if j < 147 then (if j = 144 then 0x80fff4d8d5ed947ea14f508b3c2104e027f else 0) else (if j = 147 then 0x1fb4e31938ff9015e78a514dedd167413ff else 0)) else (if j < 160 then (if j = 155 then 0x893ffe44eee99be4bceeec126f0cb856954 else 0) else (if j < 162 then (if j = 160 then 0x6c8474b783219b873b453b768545314afff else 0) else (if j = 162 then 0x817ff3d14fed537ee119608a3e74d3e19e4 else 0)))))) else (if j < 279 then (if j < 229 then (if j < 191 then (if j < 177 then (if j = 163 then 0x25ba57d16f3274b457754597f44b663cfff else 0) else (if j = 177 then 0x887f6f5cf2eddc4400bcef4efffc835cd5f else 0)) else (if j < 208 then (if j = 191 then 0x7efffeed2bf4d6f4fc98fe102e31043bd87 else 0) else (if j = 208 then 0x8dbff4e100edd90e14fd44139c9cd3f75e1 else 0))) else (if j < 245 then (if j < 237 then (if j = 229 then 0x3077e434f7f395e49faa56d20ffcbb52783 else 0) else (if j = 237 then 0x70c01493662e9cf5fb6e487796f4db4b7a0 else 0)) else (if j < 251 then (if j = 245 then 0x13fe0691682b7533d7ff4c4b752bee43fd0 else 0) else (if j < 266 then (if j = 251 then 0x37ba64f8beffd674438d4618be44a0537e1 else 0) else (if j = 266 then 0x850053cf811b5a17f780407ca46cd152bff else 0))))) else (if j < 337 then (if j < 302 then (if j < 287 then (if j = 279 then 0x897c7d98e7d761c4f8fdda129ffccb67d05 else 0) else (if j = 287 then 0x78347d592b3e2423f12892e82f9728feb else 0)) else (if j < 336 then (if j = 302 then 0x21f832cd2eff52c4f7b7570bbffd0649fbd else 0) else (if j = 336 then 0x7724857c1ebaf51bf4408b9793f72e3b1 else 0))) else (if j < 358 then (if j < 339 then (if j = 337 then 0x887ffeacafed9b94cd04da54dfc8426218e else 0) else (if j = 339 then 0x2937a49519ffcff463ab3f4e3ec93954be3 else 0)) else (if j < 388 then (if j = 358 then 0x7bfffdf52fea9445b4f8e552edd4f3435c9 else 0) else (if j < 394 then (if j = 388 then 0x86c0154b950f9b266f8f37bde5a8a35dfc1 else 0) else (if j = 394 then 0x7d7ffebd33ee5704a0cdea8dded8ce501b5 else 0)))))))

private def u (j : Nat) : Nat :=
  (if j < 388 then (if j < 348 then (if j < 333 then (if j = 162 then 0x800016fe767c27b58dfd8ca8a7e1b970dd0 else 0) else (if j = 333 then 0x80001c15bd9293d91572a123388162889a5 else 0)) else (if j < 385 then (if j = 348 then 0x803ff8cddb193bf83dc1a50eab928331e54 else 0) else (if j = 385 then 0x8000118ebbb88738eb537a5b982e1b8ca06 else 0))) else (if j < 398 then (if j < 393 then (if j = 388 then 0x800018f23d8be86531869c9b89b5e27d991 else 0) else (if j = 393 then 0x803ffe11650939470d9bcd195a551ac6070 else 0)) else (if j < 405 then (if j = 398 then 0x803ff5d27e4f6dabb50abbdc6b116a4ede2 else 0) else (if j = 405 then 0x803fc30f91755d143af8843ff9e0cd728e2 else 0))))

private theorem window0 : allNat 16 (fun k => tests 224 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 224 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 224 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 224 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 224 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 224 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 224 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 224 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 224 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 224 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 224 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 224 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 224 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 224 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 224 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 224 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 224 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 224 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 224 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 224 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 224 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 224 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 224 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 224 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 224 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 224 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 224 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 224 225 := singleton ⟨o, u, all_pairs⟩

end Source224

theorem span224 : Span 224 225 := Source224.checked

#print axioms span224
run_cmd do
  for ax in ← Lean.collectAxioms ``span224 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
