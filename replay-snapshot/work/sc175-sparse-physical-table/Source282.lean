import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source282

private def o (j : Nat) : Nat :=
  (if j < 148 then (if j < 81 then (if j < 52 then (if j < 28 then (if j = 3 then 0x89001489288439e303473bd91353cf6035e else 0) else (if j < 50 then (if j = 28 then 0x710014792a84b7f40f23315804cf7f60f85 else 0) else (if j = 50 then 0x833ffd6129618ccfdd34d64ed4fa18e64cc else 0))) else (if j < 73 then (if j < 61 then (if j = 52 then 0x8f4013bd0c6d7a5467924b18337fa44b3a2 else 0) else (if j = 61 then 0xd879dec12944fd23ed45e01013f3ff5512f else 0)) else (if j < 74 then (if j = 73 then 0x797ffd998e558adfe90fef10151170f04ce else 0) else (if j = 74 then 0xedec044bff47f8a3696c74363363c635959 else 0)))) else (if j < 133 then (if j < 106 then (if j < 89 then (if j = 81 then 0xe5b10517ff36f9748d276fb5a427ac27196 else 0) else (if j = 89 then 0x6afffdb964e304446246ee0f0f88c05994f else 0)) else (if j < 108 then (if j = 106 then 0x733ffda944ca0b14fe3bd4d4bf10fd4f962 else 0) else (if j = 108 then 0xd7339d292559bcc39979ffd5f59f255cca4 else 0))) else (if j < 143 then (if j < 137 then (if j = 133 then 0xf0f1e387ff2c7d14d9685abc844be43b4ea else 0) else (if j = 137 then 0xf46f7467ff4bf8b2b98082f9e37f723592f else 0)) else (if j < 146 then (if j = 143 then 0xe23bcf791943fee2d956f512d4d7ff4d097 else 0) else (if j = 146 then 0xe6771ed501587c325192dd94c2ffff690db else 0))))) else (if j < 246 then (if j < 219 then (if j < 198 then (if j < 153 then (if j = 148 then 0xe9f81493ff3579b37d8d6cb7546fc92f139 else 0) else (if j = 153 then 0x85fffd64efd44f14be46ee152d1935700ba else 0)) else (if j < 207 then (if j = 198 then 0x783fbd011ed147e472c4ffd26e585666557 else 0) else (if j = 207 then 0x9600160d4167ba92eb3a5e18f2976470f2e else 0))) else (if j < 241 then (if j < 232 then (if j = 219 then 0xecf30df0d8617fb29587ffd5f37384674a4 else 0) else (if j = 232 then 0x7abffcdd655f4f2fd500e24c5629dbd80ec else 0)) else (if j < 244 then (if j = 241 then 0xdeb73e29294a3f92f170ffd0744b985f0d5 else 0) else (if j = 244 then 0x807d0cc54e5b4ccffd49f28f56699fd78aa else 0)))) else (if j < 334 then (if j < 262 then (if j < 255 then (if j = 246 then 0xf0b4ef18be667ce2ad6be5da338fff56c88 else 0) else (if j = 255 then 0xd574df29195036e42566cc151487ff4e924 else 0)) else (if j < 293 then (if j = 262 then 0x8bbe3d652363083ffd75f093b4899ae98a0 else 0) else (if j = 293 then 0x87fd0ca0ed64ce7ffd71d6cf862632d589b else 0))) else (if j < 356 then (if j < 347 then (if j = 334 then 0x6d7ffced92d3c9a561f2d84ffe61315c565 else 0) else (if j = 347 then 0x76bffd114fdfcd44f1dee0109d95736d4eb else 0)) else (if j < 363 then (if j = 356 then 0xa24015215a4fba0433747196c2b78854b48 else 0) else (if j = 363 then 0xf66b92fbff4abb035594727ad363c742ce0 else 0))))))

private def u (j : Nat) : Nat :=
  (if j < 393 then (if j = 223 then 0x80001aae7e57d66806115dea95b66da5d70 else 0) else (if j < 402 then (if j = 393 then 0x803ffca14da47261fd5557601566497c310 else 0) else (if j = 402 then 0x8000177a55650e9c224977dc75924ca4e17 else 0)))

private theorem window0 : allNat 16 (fun k => tests 282 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 282 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 282 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 282 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 282 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 282 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 282 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 282 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 282 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 282 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 282 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 282 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 282 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 282 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 282 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 282 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 282 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 282 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 282 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 282 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 282 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 282 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 282 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 282 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 282 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 282 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 282 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 282 283 := singleton ⟨o, u, all_pairs⟩

end Source282

theorem span282 : Span 282 283 := Source282.checked

#print axioms span282
run_cmd do
  for ax in ← Lean.collectAxioms ``span282 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
