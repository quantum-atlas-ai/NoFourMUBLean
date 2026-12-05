import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source300

private def o (j : Nat) : Nat :=
  (if j < 194 then (if j < 120 then (if j < 85 then (if j < 30 then (if j < 23 then (if j = 11 then 0x7ffff39f4d919653534c4fbb13c5704df7a else 0) else (if j = 23 then 0xb753ffcf05690dfa4c1f816d41caafb515 else 0)) else (if j < 33 then (if j = 30 then 0x888014a8efd6134ee5a1530ffea51bf192a else 0) else (if j < 60 then (if j = 33 then 0x713ff4071070f74401b955b072fb5c8f14d else 0) else (if j = 60 then 0x73c014e989ce8d7f69524f9b7d859dce4d5 else 0)))) else (if j < 95 then (if j < 86 then (if j = 85 then 0x857ff4e35a84d8629b2f4bf7755d0d5639d else 0) else (if j = 86 then 0x11f10ffd2b50517fa895e45db4d849f5542 else 0)) else (if j < 96 then (if j = 95 then 0x65787e78016b21434fcde396132d136ff75 else 0) else (if j < 103 then (if j = 96 then 0x5980144d4ae2cf5f89405b1b8d7d24ef89b else 0) else (if j = 103 then 0x2ef554531d6252afd5264c3ff39970c755e else 0))))) else (if j < 152 then (if j < 126 then (if j < 125 then (if j = 120 then 0xbecbffcd552d26f5ce4f3d9344cb5f68fc else 0) else (if j = 125 then 0x5d4014b570e3522f50df50a22e1d2fcd8b0 else 0)) else (if j < 130 then (if j = 126 then 0x7bbff5a75259fd62e150437d42037d62998 else 0) else (if j < 135 then (if j = 130 then 0x73fff4e37e5ebd126d6446f6a23bc17e533 else 0) else (if j = 135 then 0x82bff37b6e9212624fb2417ef2ad8d4d3a1 else 0)))) else (if j < 174 then (if j < 154 then (if j = 152 then 0x27746447a962902ef4fc5175641959ffd06 else 0) else (if j = 154 then 0x6a3ffdac0e7f63c25bb9e61642d50575f74 else 0)) else (if j < 181 then (if j = 174 then 0x1cadff39085c543e48e4d6580554b7ffd1c else 0) else (if j < 183 then (if j = 181 then 0x1735033796664d3ffd31537ca2e184f20e5 else 0) else (if j = 183 then 0x703ff5537c66fd617562547e71c7cc57d2b else 0)))))) else (if j < 296 then (if j < 248 then (if j < 217 then (if j < 215 then (if j = 194 then 0x2d385487674c562ffce73bbc154139ead1d else 0) else (if j = 215 then 0x85bff4fb5a6c58421fac38bb43955d6ab7e else 0)) else (if j < 221 then (if j = 217 then 0x837ff6b7724cfa73253e45788357bb60952 else 0) else (if j < 240 then (if j = 221 then 0x2bf7c4476f5892bffcf54cbf634115df177 else 0) else (if j = 240 then 0x783ff447495b7da3c16f3c755227628f594 else 0)))) else (if j < 256 then (if j < 254 then (if j = 248 then 0x8a3f24575c9d12f163953bfff4c94a30fd3 else 0) else (if j = 254 then 0x84c014994ec44ceeb601620e2d5587ed903 else 0)) else (if j < 278 then (if j = 256 then 0x213393b37864cf1ffd1a52fff28951dfd43 else 0) else (if j < 284 then (if j = 278 then 0x86bff49369979711535041fd75c8f33abd4 else 0) else (if j = 284 then 0x26f4ffccb658c0fc0f0f45c8288cefb10b else 0))))) else (if j < 341 then (if j < 311 then (if j < 307 then (if j = 296 then 0x76bff53b656b3882e1615b73f2b7dc6d915 else 0) else (if j = 307 then 0x8b7ff4a7987f94d05bde33fe94092250fe1 else 0)) else (if j < 313 then (if j = 311 then 0x17b0bf70de55186f14a8f012644cdeffd29 else 0) else (if j < 319 then (if j = 313 then 0x843ff67b64433c53b1403279a36f5f7159e else 0) else (if j = 319 then 0x647ced100168e26437e5ef154415076cf32 else 0)))) else (if j < 352 then (if j < 349 then (if j = 341 then 0x2839944bcb52530fd4b540fb1478f8ffd36 else 0) else (if j = 349 then 0x26f604af7a5d4f3ffcf53cbf940577e0d1b else 0)) else (if j < 380 then (if j = 352 then 0x8cc0156926ca539f29553f971ea946d953c else 0) else (if j < 386 then (if j = 380 then 0x23f60f0d195c96cec096dad4356cafffd4a else 0) else (if j = 386 then 0x15f933abe95aceefd4e056fcf25533ffd0e else 0)))))))

private def u (j : Nat) : Nat :=
  (if j < 397 then (if j < 391 then (if j = 380 then 0x80001556c875a2d7e1e87e5ea6e65976a30 else 0) else (if j = 391 then 0x8000175ac5313278cd486761b88e5c899a3 else 0)) else (if j < 404 then (if j = 397 then 0x80001775a775260d20ff9c13674e27aeda4 else 0) else (if j = 404 then 0x800017a998838e3c2683915628dda297224 else 0)))

private theorem window0 : allNat 16 (fun k => tests 300 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 300 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 300 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 300 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 300 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 300 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 300 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 300 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 300 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 300 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 300 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 300 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 300 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 300 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 300 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 300 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 300 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 300 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 300 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 300 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 300 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 300 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 300 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 300 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 300 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 300 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 300 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 300 301 := singleton ⟨o, u, all_pairs⟩

end Source300

theorem span300 : Span 300 301 := Source300.checked

#print axioms span300
run_cmd do
  for ax in ← Lean.collectAxioms ``span300 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
