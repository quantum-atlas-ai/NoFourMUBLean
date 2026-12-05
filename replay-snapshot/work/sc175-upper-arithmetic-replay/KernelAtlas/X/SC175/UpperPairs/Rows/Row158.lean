import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row158
private def orth (j : Nat) : Nat := (if j < 245 then (if j < 204 then (if j < 169 then (if j < 163 then (if j = 162 then 0xe772e34bff47fb050520733ad2ebc62e94c else 0) else (if j = 163 then 0x70401d84c85dfee43565f9d8c31b625650c else 0)) else (if j < 190 then (if j = 169 then 0x854014751051ba449bc27b99022b9a3d36a else 0) else (if j = 190 then 0x1575ae895c594c4fbceaffcd659568e24d6 else 0))) else (if j < 229 then (if j < 208 then (if j = 204 then 0x828013f94565b9653b435d12b4f75f487a4 else 0) else (if j = 208 then 0xf5f10457ff233c566503613814cfeb13590 else 0)) else (if j < 231 then (if j = 229 then 0x52401e74f8ddc8f56a0af1d23f90ca43d58 else 0) else (if j < 235 then (if j = 231 then 0x68c01551353e3944ebb29156827f1748f7a else 0) else (if j = 235 then 0xa7812334e987fa53cf933917939bff417ba else 0))))) else (if j < 325 then (if j < 289 then (if j < 287 then (if j = 245 then 0x67801ead2e457d63c54beb12830fd052151 else 0) else (if j = 287 then 0x7c401ded1045fe849550fd9594f3604190f else 0)) else (if j < 299 then (if j = 289 then 0x1cf9bf3d0667c69f953eed140269b4ffcbf else 0) else (if j < 302 then (if j = 299 then 0x10f32f057f55483f9d02fc53142108ffccf else 0) else (if j = 302 then 0x66c01e154ee6ca861167dd4fbed5804853a else 0)))) else (if j < 336 then (if j < 333 then (if j = 325 then 0x187fff48ff680cef48f0ee8f0345d0f00f6 else 0) else (if j = 333 then 0x6805bcd50d57be649d54ffd5a4d2fe55120 else 0)) else (if j < 339 then (if j = 336 then 0x7dc01eb13a39fc34c140e952a497c53e54e else 0) else (if j < 384 then (if j = 339 then 0x65801ee8ecf38c44fd88f00ffe2da2590b0 else 0) else (if j = 384 then 0xa5001498ce8af9632384411c925bdd51b7a else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 339 then (if j = 299 then 0x8000181d6d7729c98db06a245796406c63d else 0) else (if j < 366 then (if j = 339 then 0x800017be7c70dc072e476d25a6020689a45 else 0) else (if j = 366 then 0x80001ace485c188756379aa5b6f19d9558e else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 158 orth unbiased (158 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 10 (fun d => checkPair 158 orth unbiased (158 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 158 pass both released edge tests. -/
theorem checked : Rows 158 159 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window208
  · exact window224
  · exact window240
end Row158

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
