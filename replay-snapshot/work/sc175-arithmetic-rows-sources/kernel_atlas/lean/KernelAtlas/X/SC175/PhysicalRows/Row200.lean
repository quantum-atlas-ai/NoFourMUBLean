import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row200

private def orth (j : Nat) : Nat := (if j < 193 then (if j < 80 then (if j < 62 then (if j < 46 then (if j < 7 then (if j = 4 then 0xeeee2dbd1cffcf25d110d3cbedb24c590d6 else 0) else (if j = 7 then 0xdb6f5d159944fd4560e4ffce66472746949 else 0)) else (if j < 57 then (if j = 46 then 0xdab7be512149fff4a0fdfd8ed427a54e935 else 0) else (if j = 57 then 0x807d1479423ff9b423ff8097426ba33cb5b else 0))) else (if j < 71 then (if j < 70 then (if j = 62 then 0x82bf840d73367c13c7ff871062f37842f9e else 0) else (if j = 70 then 0x75c01d7e384c08add53bee91f618fbeb4f9 else 0)) else (if j < 72 then (if j = 71 then 0x63001e422e5a0abc890de5d454691fe9945 else 0) else (if j = 72 then 0x92bff3b3513cba4815283bf66527f138190 else 0)))) else (if j < 111 then (if j < 100 then (if j < 94 then (if j = 80 then 0xf3e92d3188ffcbb6f8b5dc882d8e4a4e925 else 0) else (if j = 94 then 0x917ff4db474639c629456373b5539b2d593 else 0)) else (if j < 104 then (if j = 100 then 0xf2729df516fb8915b981ffc9deed7e49905 else 0) else (if j = 104 then 0x843ff41b2046fa87b92a3bfaa5bb6d5014c else 0))) else (if j < 151 then (if j < 141 then (if j = 111 then 0xfaee7de992fc85561d26f0065ffd9639960 else 0) else (if j = 141 then 0xdf349ee1723db8950915cfcea51bff4597d else 0)) else (if j < 172 then (if j = 151 then 0x987ff53b152f3c3795384eb596cb8733567 else 0) else (if j < 178 then (if j = 172 then 0x8fc01d76215a508cc4e0f28cc6f946c5151 else 0) else (if j = 178 then 0xefb46edd7b303ff4f4d1f80e864be72512b else 0)))))) else (if j < 291 then (if j < 263 then (if j < 236 then (if j < 203 then (if j = 193 then 0x833f13d96a57fa3313da5c937303ff48776 else 0) else (if j = 203 then 0xfff63e3d49fe89665504e9c93f8ded3691c else 0)) else (if j < 261 then (if j = 236 then 0xfb30ef65b520fe6514c4ee883663ff2e573 else 0) else (if j = 261 then 0x8ebd34a9a71b37e51bff9a93631f7239f40 else 0))) else (if j < 267 then (if j < 265 then (if j = 263 then 0x7a7f449d52463b62ebff7e94d20b954d36e else 0) else (if j = 265 then 0xee6add913cffcba5f12bf089ed45fa5ace9 else 0)) else (if j < 268 then (if j = 267 then 0xda74ed197e43fe84ad1affd076233d48116 else 0) else (if j < 271 then (if j = 268 then 0x913ff4bb284c7bd5656471f6c5a35c3812a else 0) else (if j = 271 then 0x833ff20f654a3bb8392724fd54b3d557939 else 0))))) else (if j < 321 then (if j < 297 then (if j < 292 then (if j = 291 then 0x85ff0339633efb2493ff641183f7cd35bb9 else 0) else (if j = 292 then 0x81c01d4dd6598d8d2550d51135c182e0127 else 0)) else (if j < 312 then (if j = 297 then 0x877ff2db784f7c26952e4cfb63ffc644d40 else 0) else (if j = 312 then 0x893f356dcd0c36d4f3ffb051d2972e48b2d else 0))) else (if j < 354 then (if j < 353 then (if j = 321 then 0xf1b2cdf1c32f7f0528cbffcbf757782c944 else 0) else (if j = 353 then 0xebb42e6d7c3c7f5480e3ffcb14fb9f4a14b else 0)) else (if j < 359 then (if j = 354 then 0xe7395f4146357ff3cd23f81134abeb454e2 else 0) else (if j < 381 then (if j = 359 then 0x987ff4fb332e788895293832965fc9311d2 else 0) else (if j = 381 then 0x86fff4659f3e7993dbc07a51234b9250761 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 373 then (if j < 321 then (if j = 297 then 0x800016ca02a3de7646447dd599b9eb79a71 else 0) else (if j = 321 then 0x80001792427712aa264b5e1c88ca0d84271 else 0)) else (if j < 386 then (if j = 373 then 0x803ff6170187d6a9ad8692814cb6cd1d732 else 0) else (if j < 407 then (if j = 386 then 0x803ff72100af154db9bb636de63aba53a00 else 0) else (if j = 407 then 0x803ba862c1bcd13c80017750a71ed26aad7 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 200 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 200 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 200 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 200 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 200 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 200 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 200 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 200 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 200 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 200 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 200 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 200 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 200 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 200 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 200 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 200 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 200 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 200 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 200 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 200 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 200 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 200 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 200 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 200 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 200 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 200 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 200. -/
theorem checked : Rows 200 201 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row200

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
