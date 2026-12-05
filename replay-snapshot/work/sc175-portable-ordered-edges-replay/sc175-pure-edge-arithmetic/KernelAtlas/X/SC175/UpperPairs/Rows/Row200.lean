import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row200
private def orth (j : Nat) : Nat := (if j < 291 then (if j < 265 then (if j < 261 then (if j < 236 then (if j = 203 then 0xfff63e3d49fe89665504e9c93f8ded3691c else 0) else (if j = 236 then 0xfb30ef65b520fe6514c4ee883663ff2e573 else 0)) else (if j < 263 then (if j = 261 then 0x8ebd34a9a71b37e51bff9a93631f7239f40 else 0) else (if j = 263 then 0x7a7f449d52463b62ebff7e94d20b954d36e else 0))) else (if j < 268 then (if j < 267 then (if j = 265 then 0xee6add913cffcba5f12bf089ed45fa5ace9 else 0) else (if j = 267 then 0xda74ed197e43fe84ad1affd076233d48116 else 0)) else (if j < 271 then (if j = 268 then 0x913ff4bb284c7bd5656471f6c5a35c3812a else 0) else (if j = 271 then 0x833ff20f654a3bb8392724fd54b3d557939 else 0)))) else (if j < 321 then (if j < 297 then (if j < 292 then (if j = 291 then 0x85ff0339633efb2493ff641183f7cd35bb9 else 0) else (if j = 292 then 0x81c01d4dd6598d8d2550d51135c182e0127 else 0)) else (if j < 312 then (if j = 297 then 0x877ff2db784f7c26952e4cfb63ffc644d40 else 0) else (if j = 312 then 0x893f356dcd0c36d4f3ffb051d2972e48b2d else 0))) else (if j < 354 then (if j < 353 then (if j = 321 then 0xf1b2cdf1c32f7f0528cbffcbf757782c944 else 0) else (if j = 353 then 0xebb42e6d7c3c7f5480e3ffcb14fb9f4a14b else 0)) else (if j < 359 then (if j = 354 then 0xe7395f4146357ff3cd23f81134abeb454e2 else 0) else (if j < 381 then (if j = 359 then 0x987ff4fb332e788895293832965fc9311d2 else 0) else (if j = 381 then 0x86fff4659f3e7993dbc07a51234b9250761 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 373 then (if j < 321 then (if j = 297 then 0x800016ca02a3de7646447dd599b9eb79a71 else 0) else (if j = 321 then 0x80001792427712aa264b5e1c88ca0d84271 else 0)) else (if j < 386 then (if j = 373 then 0x803ff6170187d6a9ad8692814cb6cd1d732 else 0) else (if j < 407 then (if j = 386 then 0x803ff72100af154db9bb636de63aba53a00 else 0) else (if j = 407 then 0x803ba862c1bcd13c80017750a71ed26aad7 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 200 orth unbiased (200 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 200 orth unbiased (200 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 200 orth unbiased (200 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 200 orth unbiased (200 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 200 orth unbiased (200 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 200 orth unbiased (200 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 200 orth unbiased (200 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 200 orth unbiased (200 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 200 orth unbiased (200 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 200 orth unbiased (200 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 200 orth unbiased (200 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 200 orth unbiased (200 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 200 orth unbiased (200 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 200 pass both released edge tests. -/
theorem checked : Rows 200 201 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
  · exact window160
  · exact window176
  · exact window192
end Row200

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
