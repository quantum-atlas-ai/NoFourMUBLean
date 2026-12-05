import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source155

private def o (j : Nat) : Nat :=
  (if j < 180 then (if j < 100 then (if j < 70 then (if j < 12 then (if j < 6 then (if j = 4 then 0x11b38295226afbd43fc25391f3f7ac3b3ff else 0) else (if j = 6 then 0x2936be01364eff042d14ffd144076653539 else 0)) else (if j < 45 then (if j = 12 then 0x2c389e80e65aff838934ffd7a41b88484d9 else 0) else (if j = 45 then 0x70c0137bab433906953652b7c383fe3817b else 0))) else (if j < 80 then (if j < 71 then (if j = 70 then 0x7600143b873ffaa61d3a6779e48b7c3a93e else 0) else (if j = 71 then 0x5b00140fd852f914b51d767a52d38031588 else 0)) else (if j < 83 then (if j = 80 then 0x37c92e94f4b7fa373f367901263ff3a7e2 else 0) else (if j = 83 then 0x783ffdd11ccacef5fdd6ea53adad2e4f546 else 0)))) else (if j < 145 then (if j < 111 then (if j < 105 then (if j = 100 then 0x1e33a3312b7a78c3aba94c97132fff40393 else 0) else (if j = 105 then 0x7dffce559c59c8ef5506ffcf550d42e88e6 else 0)) else (if j < 118 then (if j = 111 then 0x10b6c3d923577e02b3ff7456d0eff843383 else 0) else (if j = 118 then 0x1a792f81094abec414fbf394d417ff34d0e else 0))) else (if j < 168 then (if j < 157 then (if j = 145 then 0x23f69f1d284c7b148d0cdd116323ff4b583 else 0) else (if j = 157 then 0x7dbffe2913ebcb74e9c3ffcf0df91c604f6 else 0)) else (if j < 172 then (if j = 168 then 0x85fffe64e4e80fe4d5b0e652add18a5f8c2 else 0) else (if j = 172 then 0x948011d3ac5e3a16114546ff12a7d758912 else 0))))) else (if j < 225 then (if j < 203 then (if j < 184 then (if j < 182 then (if j = 180 then 0x727ffdf56ad50fd67d28cd929ddde140d46 else 0) else (if j = 182 then 0x83fffdcd1ae713b5b92ecbd37cfa17604c4 else 0)) else (if j < 197 then (if j = 184 then 0x80fffd7d63634f6e7d1ce2ce55b9a9d8d15 else 0) else (if j = 197 then 0x787ffdc10c724f8de549d710b40216d4531 else 0))) else (if j < 222 then (if j < 211 then (if j = 203 then 0xa6ef32529527b743fff7496024fd232f9e else 0) else (if j = 211 then 0x737ffe09c95c8f1e7cb2f68c35dd54d753c else 0)) else (if j < 224 then (if j = 222 then 0x877ffe9d526447cec948e313f3459af48f8 else 0) else (if j = 224 then 0x773ffec126f0cb856954e44eee99be4bcee else 0)))) else (if j < 292 then (if j < 270 then (if j < 265 then (if j = 225 then 0x1f349dc1464d7f0528dbffd2655b4d3cd46 else 0) else (if j = 265 then 0x1efa830935827b434b7a39d24453ff443d2 else 0)) else (if j < 288 then (if j = 270 then 0x267ccf88d759ff635515f2d6926fff4b504 else 0) else (if j = 288 then 0x5480146bc23d3a755135737593ebc22518a else 0))) else (if j < 322 then (if j < 304 then (if j = 292 then 0x70c013a39b5af97469627ebb437f4c4311a else 0) else (if j = 304 then 0xfb83fcd532c3ff478ecf7cb64b3f838566 else 0)) else (if j < 330 then (if j = 322 then 0x698012dbcb4a3be589376ebb831fc136d2c else 0) else (if j < 364 then (if j = 330 then 0x7d3ffea5675fcacee50bed4d2479d8e3cf4 else 0) else (if j = 364 then 0x7d7ffe6dbc5bce2e18d2e3d0f47955ead44 else 0)))))))

private def u (j : Nat) : Nat :=
  (if j < 364 then (if j < 118 then (if j = 6 then 0x800018ae3f9855f7e1dd67a327b1f386639 else 0) else (if j < 322 then (if j = 118 then 0x800015e1f970df69c2666f20273dcf9225a else 0) else (if j = 322 then 0x800015e1c6995fa8a63a76dc9791e89523c else 0))) else (if j < 385 then (if j < 373 then (if j = 364 then 0x800015b21594e80819a666e228024e69650 else 0) else (if j = 373 then 0x800015dee25b1d49f5ea6da4a5f1f991a45 else 0)) else (if j < 406 then (if j = 385 then 0x800015ae827b4f78cafd7cdbc5665497647 else 0) else (if j = 406 then 0x8000184dceaec9baae1d7a5a2871bf9ce27 else 0))))

private theorem window0 : allNat 16 (fun k => tests 155 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 155 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 155 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 155 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 155 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 155 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 155 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 155 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 155 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 155 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 155 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 155 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 155 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 155 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 155 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 155 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 155 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 155 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 155 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 155 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 155 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 155 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 155 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 155 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 155 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 155 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 155 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 155 156 := singleton ⟨o, u, all_pairs⟩

end Source155

theorem span155 : Span 155 156 := Source155.checked

#print axioms span155
run_cmd do
  for ax in ← Lean.collectAxioms ``span155 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
