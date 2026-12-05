import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row113

private def orth (j : Nat) : Nat := (if j < 148 then (if j < 81 then (if j < 52 then (if j < 28 then (if j = 3 then 0x988014ecd961fd8303cd5517a1bfdc503a7 else 0) else (if j < 50 then (if j = 28 then 0x818014f4f65bbb442f9f5016c35f7c503c2 else 0) else (if j = 50 then 0x877ffd01806ecbce8529db91b4ddbfdc510 else 0))) else (if j < 73 then (if j < 61 then (if j = 52 then 0xa04074c0bd4afdc437ff66d7f1dfa93d7d0 else 0) else (if j = 61 then 0xcd797d25503b3ff56123e81053ebb046598 else 0)) else (if j < 74 then (if j = 73 then 0x7dfffd1dee63ca2e8cf6f1d3651512e6113 else 0) else (if j = 74 then 0xf0ee84bbff433bf468ed6439c39fe222981 else 0)))) else (if j < 133 then (if j < 106 then (if j < 89 then (if j = 81 then 0xe5b3859bff32fcf580a260b8e4afc3109bf else 0) else (if j = 89 then 0x70bffd9950f1c4561db7edce3f0d2f4c544 else 0)) else (if j < 108 then (if j = 106 then 0x78bffd4146d90a769db8d4933e7d7541d61 else 0) else (if j = 108 then 0xcc332bd546523f34a95fffd6358ee34e120 else 0))) else (if j < 143 then (if j < 137 then (if j = 133 then 0xef74244fee26bff5d4f0497ed4cbe42b92a else 0) else (if j = 137 then 0xf5f1d51fff42bda394f271bda41b801f15d else 0)) else (if j < 146 then (if j = 143 then 0xce78dd1d503f3ff4894cf1d3c5078240938 else 0) else (if j = 146 then 0xddb70d41204c3ff3f564e7d412cfb858d51 else 0))))) else (if j < 255 then (if j < 219 then (if j < 198 then (if j < 153 then (if j = 148 then 0xe93b0527ff2a7f8480f7567b752bdd19166 else 0) else (if j = 153 then 0x8a3ffd28d9e7cd8671caed930c5998674ce else 0)) else (if j < 207 then (if j = 198 then 0x7d7f0d0113dfc795fa38ffd15e08bd56953 else 0) else (if j = 207 then 0xa5c016250042fe12dbd575d790cf746277f else 0))) else (if j < 244 then (if j < 241 then (if j = 219 then 0xda71ac19115abff4556bfa9673af235bd32 else 0) else (if j = 241 then 0xcdb55c755a44fff48955fb51f4733554952 else 0)) else (if j < 246 then (if j = 244 then 0x85bfacb5a169495f3d2affd1863938d44d2 else 0) else (if j = 246 then 0xe3f47d10ea5cbff42958ec994383a746919 else 0)))) else (if j < 334 then (if j < 283 then (if j < 262 then (if j = 255 then 0xdb37fec11441bd84a534e593a3d7ff3bd4d else 0) else (if j = 262 then 0x92fffd65846e039f2d67fcd694012ceb8cb else 0)) else (if j < 293 then (if j = 283 then 0x3784600577b6506f16e434d3d2f63cdc387 else 0) else (if j = 293 then 0x8e3ffcbd2c71c9df955ce610f5b5dad64b9 else 0))) else (if j < 363 then (if j < 356 then (if j = 334 then 0x72bffc5598e389e74556d54ead8db052d63 else 0) else (if j = 356 then 0xb30115fd1228fcb40bff8c56d0e78949f79 else 0)) else (if j < 365 then (if j = 363 then 0xfaae0393ff433eb4311a61fe6397d63390a else 0) else (if j = 365 then 0x7e0042e4fb617d1473da44138427ff39bca else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j = 393 then 0x803ffd0d409fae735d415a5d7522b373ef7 else 0) else (if j = 402 then 0x800016e25e67cfebe2557a9b75764e9b646 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 113 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 113 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 113 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 113 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 113 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 113 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 113 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 113 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 113 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 113 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 113 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 113 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 113 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 113 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 113 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 113 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 113 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 113 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 113 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 113 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 113 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 113 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 113 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 113 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 113 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 113 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 113. -/
theorem checked : Rows 113 114 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row113

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
