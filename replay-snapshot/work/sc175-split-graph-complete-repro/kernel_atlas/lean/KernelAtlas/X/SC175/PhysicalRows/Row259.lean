import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row259

private def orth (j : Nat) : Nat := (if j < 163 then (if j < 84 then (if j < 31 then (if j < 16 then (if j < 14 then (if j = 0 then 0x7a001f28cce7d2450965e6169e599e51087 else 0) else (if j = 14 then 0x90001445796976d4cf316816947b754b338 else 0)) else (if j < 25 then (if j = 16 then 0x1bf97ffce344120f551ae58ab4aa13f08c1 else 0) else (if j = 25 then 0x8ac2efc0e34db5c52d4fd456e457ff4890a else 0))) else (if j < 58 then (if j < 43 then (if j = 31 then 0xe1b9520bff43b9d489b288bb6377a4324de else 0) else (if j = 43 then 0x10b4effd6546d30e40c1ee4ca4a57be8537 else 0)) else (if j < 76 then (if j = 58 then 0x950012017861f8d6176e59d0e59ba830bbb else 0) else (if j < 78 then (if j = 76 then 0xda32400763e0cf8921d97d3aac2d724e4ac else 0) else (if j = 78 then 0xf037d1efdc3b3a1665835fbff383c0434d6 else 0))))) else (if j < 136 then (if j < 109 then (if j < 99 then (if j = 84 then 0x5705ee40e3e58d851ddaffd30ded3054cd2 else 0) else (if j = 99 then 0xeab0e0e3ba4ab836d5ac50fd933bff5d0a3 else 0)) else (if j < 128 then (if j = 109 then 0x14f8affd383395af3cd1de4755e9d7e7d24 else 0) else (if j = 128 then 0x69c15f1ca0ed5274bd8effd66d598f61c2f else 0))) else (if j < 147 then (if j < 144 then (if j = 136 then 0xebb7129bff36b7f5c5916ab9335ff629153 else 0) else (if j = 144 then 0xf1ece20bd13637a7e961463cd397ff45522 else 0)) else (if j < 150 then (if j = 147 then 0x8d401f2ce6f9d48534d4e194fdbe4b5481e else 0) else (if j < 162 then (if j = 150 then 0x6c001f80f8473b8594eff9d154efac3f121 else 0) else (if j = 162 then 0xe9725177f74339760987657b02dbff3dd0f else 0)))))) else (if j < 287 then (if j < 208 then (if j < 169 then (if j < 164 then (if j = 163 then 0x74001f44b756f8b4956cef56f427a1574cd else 0) else (if j = 164 then 0xc134a41fa7c6c016a28e7ab18e09763a51c else 0)) else (if j < 190 then (if j = 169 then 0x8c8013f97849b725679a8497b3eb7334337 else 0) else (if j = 190 then 0xdb67ffd343350afd101fc49d5c181f2cb6 else 0))) else (if j < 235 then (if j < 229 then (if j = 208 then 0xef6f837fb520b7a7a18957f5a4d3ff2ad69 else 0) else (if j = 229 then 0x5e802f58cdeb0b8489d6f6925ffcf842501 else 0)) else (if j < 245 then (if j = 235 then 0xb00082893284f95457703c16248fff3b7a0 else 0) else (if j < 251 then (if j = 245 then 0x6bc0bffd2340b7641560e111242bf755913 else 0) else (if j = 251 then 0x55024eec6bd95164d62affd77e20df574c6 else 0))))) else (if j < 325 then (if j < 299 then (if j < 289 then (if j = 287 then 0x81001f750e3c78b51d52f253b5bba7438da else 0) else (if j = 289 then 0x21b7cf98f0500daea568dd93237dc8ffcb2 else 0)) else (if j < 302 then (if j = 299 then 0x1571af656d3c0e7ec931ea51e4d132ffcd4 else 0) else (if j = 302 then 0x72c01f1517f2cd54fd44e690af4d98484ce else 0))) else (if j < 336 then (if j < 333 then (if j = 325 then 0x1dbd4ffcdd4c52ee8126dace23e9ecf50f8 else 0) else (if j = 333 then 0x6b026ea8ef507d046d3bffd32523664f8e3 else 0)) else (if j < 339 then (if j = 336 then 0x84011ffd383335f55149d991f54ffc42923 else 0) else (if j < 384 then (if j = 339 then 0x6ec01f9ccffd4de3ed7df990ceb1ae58452 else 0) else (if j = 384 then 0xac8014392d8776b3bb4f495bf3bfc04c73c else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j = 393 then 0x803ffc75037aff31959ea492fab2393029a else 0) else (if j = 403 then 0x800019438d93d9e0d2035b1f689e869a588 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 259 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 259 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 259 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 259 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 259 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 259 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 259 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 259 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 259 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 259 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 259 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 259 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 259 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 259 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 259 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 259 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 259 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 259 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 259 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 259 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 259 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 259 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 259 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 259 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 259 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 259 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 259. -/
theorem checked : Rows 259 260 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row259

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
