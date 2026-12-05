import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row158

private def orth (j : Nat) : Nat := (if j < 163 then (if j < 84 then (if j < 31 then (if j < 16 then (if j < 14 then (if j = 0 then 0x6f801de500d6d146258fd8d5fd619554500 else 0) else (if j = 14 then 0x89001499216cfa03ef6a5f57b2f79651f6e else 0)) else (if j < 25 then (if j = 16 then 0x1a7a9f30ff620beffcf0f24c3425f9e88d1 else 0) else (if j = 25 then 0x86c01ee4da51bc648540e6574313f441935 else 0))) else (if j < 58 then (if j < 43 then (if j = 31 then 0xdaf8d413ff4b3ab35152953ae3835825d2e else 0) else (if j = 43 then 0xdb65f3d8a630deec88bffce54295ae1d32 else 0)) else (if j < 78 then (if j = 58 then 0x8e4012952967fb052b9954528493b8367d2 else 0) else (if j = 78 then 0xec37e387f243bc74ed1d6bfff3738033d27 else 0)))) else (if j < 136 then (if j < 109 then (if j < 99 then (if j = 84 then 0x4ac57ddcf5dd4a15fdffffd27d850455121 else 0) else (if j = 99 then 0xf1733213f94afc554143557f8293ff480f1 else 0)) else (if j < 128 then (if j = 109 then 0x103adf214f54d05ffc92efc825c1b1e011d else 0) else (if j = 128 then 0x5e401e68b1e190b5eda9f7959c4d886489c else 0))) else (if j < 147 then (if j < 144 then (if j = 136 then 0xe2b6145fff41b984a922793893aba01e590 else 0) else (if j = 144 then 0xf52e333fff397b36bceb4d3dc35bec3116a else 0)) else (if j < 150 then (if j = 147 then 0x81801de120eb126690f1d0133cbe4f54cbc else 0) else (if j < 162 then (if j = 150 then 0x6741cd91164fbf954cfbffd3942f564255d else 0) else (if j = 162 then 0xe772e34bff47fb050520733ad2ebc62e94c else 0)))))) else (if j < 287 then (if j < 208 then (if j < 190 then (if j < 169 then (if j = 163 then 0x70401d84c85dfee43565f9d8c31b625650c else 0) else (if j = 169 then 0x854014751051ba449bc27b99022b9a3d36a else 0)) else (if j < 204 then (if j = 190 then 0x1575ae895c594c4fbceaffcd659568e24d6 else 0) else (if j = 204 then 0x828013f94565b9653b435d12b4f75f487a4 else 0))) else (if j < 231 then (if j < 229 then (if j = 208 then 0xf5f10457ff233c566503613814cfeb13590 else 0) else (if j = 229 then 0x52401e74f8ddc8f56a0af1d23f90ca43d58 else 0)) else (if j < 235 then (if j = 231 then 0x68c01551353e3944ebb29156827f1748f7a else 0) else (if j < 245 then (if j = 235 then 0xa7812334e987fa53cf933917939bff417ba else 0) else (if j = 245 then 0x67801ead2e457d63c54beb12830fd052151 else 0))))) else (if j < 325 then (if j < 299 then (if j < 289 then (if j = 287 then 0x7c401ded1045fe849550fd9594f3604190f else 0) else (if j = 289 then 0x1cf9bf3d0667c69f953eed140269b4ffcbf else 0)) else (if j < 302 then (if j = 299 then 0x10f32f057f55483f9d02fc53142108ffccf else 0) else (if j = 302 then 0x66c01e154ee6ca861167dd4fbed5804853a else 0))) else (if j < 336 then (if j < 333 then (if j = 325 then 0x187fff48ff680cef48f0ee8f0345d0f00f6 else 0) else (if j = 333 then 0x6805bcd50d57be649d54ffd5a4d2fe55120 else 0)) else (if j < 339 then (if j = 336 then 0x7dc01eb13a39fc34c140e952a497c53e54e else 0) else (if j < 384 then (if j = 339 then 0x65801ee8ecf38c44fd88f00ffe2da2590b0 else 0) else (if j = 384 then 0xa5001498ce8af9632384411c925bdd51b7a else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 339 then (if j = 299 then 0x8000181d6d7729c98db06a245796406c63d else 0) else (if j < 366 then (if j = 339 then 0x800017be7c70dc072e476d25a6020689a45 else 0) else (if j = 366 then 0x80001ace485c188756379aa5b6f19d9558e else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 158 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 158 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 158 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 158 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 158 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 158 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 158 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 158 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 158 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 158 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 158 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 158 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 158 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 158 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 158 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 158 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 158 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 158 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 158 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 158 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 158 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 158 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 158 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 158 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 158 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 158 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 158. -/
theorem checked : Rows 158 159 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row158

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
