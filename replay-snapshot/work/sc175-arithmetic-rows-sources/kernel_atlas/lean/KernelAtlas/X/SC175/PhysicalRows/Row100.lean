import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row100

private def orth (j : Nat) : Nat := (if j < 177 then (if j < 97 then (if j < 59 then (if j < 35 then (if j < 31 then (if j = 16 then 0x5ec014da39e54b9d40f35dceef8164e1ccf else 0) else (if j = 31 then 0xafc262e32c3d132a3f685975a211af443ff else 0)) else (if j < 43 then (if j = 35 then 0x92c013dd89f28b65db8a578b5e0da83cfcf else 0) else (if j = 43 then 0x7680151995ea105e48e6558b2e9130dfda6 else 0))) else (if j < 77 then (if j < 75 then (if j = 59 then 0x1f761ffd5aeccef5b099f90ade7d3c38db2 else 0) else (if j = 75 then 0x387c0ffd52dd8746313ad7cddc24c34eebd else 0)) else (if j < 78 then (if j = 77 then 0xe5f365a94e40fff35b70245a2687553ffd9 else 0) else (if j = 78 then 0xaac0145b9b2b8f189b8a3fbb332da53cfeb else 0)))) else (if j < 124 then (if j < 109 then (if j < 99 then (if j = 97 then 0xd978938596297ff58f824b0ee7d3cb2e370 else 0) else (if j = 99 then 0xa900157f601495782f8e397c92a129617fa else 0)) else (if j < 117 then (if j = 109 then 0x740013d9bfe7cd7e653c7205be0d67d8990 else 0) else (if j = 117 then 0x103a0ffcd8f31304fceef64f2ec0d346d97 else 0))) else (if j < 144 then (if j < 136 then (if j = 124 then 0x27362ffcf4e70fc4f538c9d02e447f62e3c else 0) else (if j = 136 then 0x9f401403474792d8435d55b43455ca387a7 else 0)) else (if j < 149 then (if j = 144 then 0x85401587603b53d68775497b35cd574c72d else 0) else (if j < 155 then (if j = 149 then 0x874014e556e89074ef8d4b4f6ed55e53f7a else 0) else (if j = 155 then 0xe233a4c97132fff403933312b7a78c3aba9 else 0)))))) else (if j < 279 then (if j < 210 then (if j < 200 then (if j < 190 then (if j = 177 then 0xf53545f15a33bff297b7335115c7d042bd8 else 0) else (if j = 190 then 0x6dc01525cedd91bd3d095bd0adc953e0940 else 0)) else (if j < 208 then (if j = 200 then 0xdf29ffc9deed7e49905df516fb8915b981 else 0) else (if j = 208 then 0x780014477a5453758f8a57b388359a24b31 else 0))) else (if j < 247 then (if j < 230 then (if j = 210 then 0x7fc1545d39f1d0e52b914ed36d614b3b7ff else 0) else (if j = 230 then 0x6a0014792ae94e956bd153d0dfdd363e37f else 0)) else (if j < 258 then (if j = 247 then 0x2af5dffd3fe24f94a118de4bbdb0c761e12 else 0) else (if j = 258 then 0x1431bfb904ecd55530baebcd9ffcfe47160 else 0)))) else (if j < 325 then (if j < 290 then (if j < 289 then (if j = 279 then 0xe86de68d7a317c639b714113352b7e407ff else 0) else (if j = 289 then 0x5003250253e1cfbdbc7c5095fffd23f007d else 0)) else (if j < 299 then (if j = 290 then 0x754013bd8be689f677b1648c8f2d9432f7c else 0) else (if j = 299 then 0x670014b5e1e8d3de248947568e2500fecf7 else 0))) else (if j < 344 then (if j < 337 then (if j = 325 then 0x55c2e49a11df8fbe28c5664d7ffd1add901 else 0) else (if j = 337 then 0xe97285595b1d3ff5079c534f8513fb2b7cf else 0)) else (if j < 358 then (if j = 344 then 0x764012ed80f08ee62b8a62d06d916a2e3e8 else 0) else (if j < 390 then (if j = 358 then 0xcb39f291a2433ff52b642b54fa673836758 else 0) else (if j = 390 then 0x74c164117ce3cfc4f3b9558dbffd3b51b50 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 394 then (if j < 348 then (if j = 344 then 0x800016222b53668a1e118f5c574e6b8bd91 else 0) else (if j = 348 then 0x800015b6433971291614775e676ab8815a7 else 0)) else (if j < 398 then (if j = 394 then 0x800019a6ac899418d1529f20477de0845af else 0) else (if j = 398 then 0x803f1a86039e9a5cf0016a8dd7b6d972ee7 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 100 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 100 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 100 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 100 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 100 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 100 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 100 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 100 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 100 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 100 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 100 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 100 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 100 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 100 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 100 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 100 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 100 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 100 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 100 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 100 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 100 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 100 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 100 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 100 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 100 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 100 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 100. -/
theorem checked : Rows 100 101 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row100

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
