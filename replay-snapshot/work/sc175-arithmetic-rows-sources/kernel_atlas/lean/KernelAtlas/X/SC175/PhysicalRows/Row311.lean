import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row311

private def orth (j : Nat) : Nat := (if j < 216 then (if j < 87 then (if j < 37 then (if j < 15 then (if j < 10 then (if j = 8 then 0x608011a57078f9c4ff695411f4afc63d3ab else 0) else (if j = 10 then 0xdf772f34e347d46ffcecde05d5a23ee1101 else 0)) else (if j < 34 then (if j = 15 then 0x82001fa0e05f38240d37e19522ffea5951b else 0) else (if j = 34 then 0xec709ec55c4cd15f58d5ffcb95bd5bde106 else 0))) else (if j < 50 then (if j < 48 then (if j = 37 then 0xf234effd1150112ff8a1fb07547dd1e511b else 0) else (if j = 48 then 0x7c401ee11be314b41d4fd7d44e05d06447d else 0)) else (if j < 73 then (if j = 50 then 0x25b95297ff4eb7c4618d807bb247953d12a else 0) else (if j = 73 then 0x19b3430bff3738e5d95f6f77a337e12c56a else 0)))) else (if j < 121 then (if j < 98 then (if j < 89 then (if j = 87 then 0x6e812ffcf657f5a34182dcd733dbf65bcc0 else 0) else (if j = 89 then 0x678014894b813753b32e58d9f36f725cf3e else 0)) else (if j < 106 then (if j = 98 then 0xaa801ee4d7d3ce03e249fe946ef4985c0fc else 0) else (if j = 106 then 0x6c4013e53f663764c38a721a13135a45365 else 0))) else (if j < 138 then (if j < 129 then (if j = 121 then 0xe974ffa0e1558e3ffcfdf50b93d5f9ee0ce else 0) else (if j = 129 then 0x7dc01f58ddcb9314e5b4e2189e09654e4d0 else 0)) else (if j < 173 then (if j = 138 then 0x6b80affd0a51f4b4a53bd6152453f84b91b else 0) else (if j < 198 then (if j = 173 then 0x76c01f5cb65b7b548131ff5694678e4e0bb else 0) else (if j = 198 then 0x448213b941a1f742db2137db8373ff56336 else 0)))))) else (if j < 320 then (if j < 262 then (if j < 244 then (if j < 232 then (if j = 216 then 0x95801f390de20c1479befcd0eea53d52cce else 0) else (if j = 232 then 0x1c339173ff507905518062fd8233e64b4fe else 0)) else (if j < 257 then (if j = 244 then 0x1a7442dfac38b85621ae64f733b7ff42505 else 0) else (if j = 257 then 0x96801eecddde13b351e0ee560dd53f70c71 else 0))) else (if j < 293 then (if j < 285 then (if j = 262 then 0x21b9f35bff3b36d475b57ff3c327e62b169 else 0) else (if j = 285 then 0xe63b4f74b056104ffd19e8cbd40dfdf50cb else 0)) else (if j < 300 then (if j = 293 then 0x1bbfb223ff467b63bdbb843d228fd43f4aa else 0) else (if j < 317 then (if j = 300 then 0xe8b0bf012644cdeffd29f70de55186f14a8 else 0) else (if j = 317 then 0x8bc01f1141d8ccc495a7e090bf793646945 else 0))))) else (if j < 347 then (if j < 343 then (if j < 334 then (if j = 320 then 0xd0ba8e605864133ffd4ee44aa4de73d88b9 else 0) else (if j = 334 then 0x730013c9a16477350f277394544b684ef37 else 0)) else (if j < 346 then (if j = 343 then 0x85801f310d5279b4652af412647f9d51908 else 0) else (if j = 346 then 0x8d001f00d760fa935168f755a3a38b62ccb else 0))) else (if j < 362 then (if j < 360 then (if j = 347 then 0x618012c17c87f82506f34790f5df934d794 else 0) else (if j = 360 then 0x45c391a51d8db8e4b78935d6a4a3ff387b6 else 0)) else (if j < 376 then (if j = 362 then 0x69466f791a56f2c4bd52c1561453ff4ed4c else 0) else (if j < 399 then (if j = 376 then 0xf4b2dffd4d4b0eef6cbeefce13b97efb904 else 0) else (if j = 399 then 0xe4b49f18fa48123ffcfdf586c5ea03d98db else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 372 then (if j = 317 then 0x800015c2609760da3539792795921b9e1ac else 0) else (if j < 391 then (if j = 372 then 0x80001705dd3d2b68e2816e25664a39921e0 else 0) else (if j = 391 then 0x80001a8e642e3d44f5309726f87e0f6c557 else 0))) else (if j < 399 then (if j = 392 then 0x803ff7c24565a1e36f3dad1c951dc1c5166 else 0) else (if j < 401 then (if j = 399 then 0x80001816766e201522847d2bb775b384daf else 0) else (if j = 401 then 0x803ff1fc40ad69e80becb4dc9bb97574530 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 311 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 311 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 311 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 311 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 311 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 311 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 311 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 311 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 311 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 311 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 311 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 311 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 311 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 311 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 311 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 311 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 311 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 311 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 311 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 311 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 311 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 311 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 311 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 311 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 311 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 311 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 311. -/
theorem checked : Rows 311 312 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row311

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
