import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row035

private def orth (j : Nat) : Nat := (if j < 197 then (if j < 104 then (if j < 72 then (if j < 12 then (if j < 6 then (if j = 4 then 0x7000147cf2ea955487cf3ed54e450d487f2 else 0) else (if j = 6 then 0x46037ef914dee1055c4bf34e5ffd2c4d4ee else 0)) else (if j < 46 then (if j = 12 then 0x41443d749dd8a90574b6ec542ffd4351c83 else 0) else (if j = 46 then 0x994018c4ee50b3e3bb73401c530f6d5bf9c else 0))) else (if j < 94 then (if j < 80 then (if j = 72 then 0x36be15d4a1df973ffcfa528fcd1083e266a else 0) else (if j = 80 then 0x52c0141122dc143513e346d1bf4d2f4f78a else 0)) else (if j < 100 then (if j = 94 then 0x1cb9956119ead4effc974a514fd080f058f else 0) else (if j = 100 then 0x6d401578b5e0da83cfcf3dd89f28b65db8a else 0)))) else (if j < 141 then (if j < 111 then (if j < 105 then (if j = 104 then 0x17beb4f925f18d0ffd07540a9e48f1e49f2 else 0) else (if j = 105 then 0xdcb2e3b3ff4915a41b914b3548756816ba1 else 0)) else (if j < 118 then (if j = 111 then 0x5e42a4710ad6191473d454544ffce15732f else 0) else (if j = 118 then 0x52401d8cb7dc2255ccddde94dfa0eb59501 else 0))) else (if j < 151 then (if j < 145 then (if j = 141 then 0x91c0176d3b34733537995d53a31fb6463bb else 0) else (if j = 145 then 0x5540ef3ccce19c8518d1d691affc626a183 else 0)) else (if j < 178 then (if j = 151 then 0x227df5112de4d5df50ca4a132ddc9bffd94 else 0) else (if j < 184 then (if j = 178 then 0x7d4015a8f84739551ba737d7a67f9f3f76c else 0) else (if j = 184 then 0xf0eda2dfe93296f5f3ab497a25b10631fff else 0)))))) else (if j < 268 then (if j < 225 then (if j < 211 then (if j < 203 then (if j = 197 then 0xe82a933f8c409757934b4d3683e56541bff else 0) else (if j = 203 then 0x7b801448efe296f4f7c954960f08ee43393 else 0)) else (if j < 222 then (if j = 211 then 0xe833e403ff3357145bae42bc8718f535b9e else 0) else (if j = 222 then 0xee6e124bfd4892b64b9252f585b5ad113ff else 0))) else (if j < 265 then (if j < 236 then (if j = 225 then 0x5c801e0113e2dd76347deed19ee94739d44 else 0) else (if j = 236 then 0x63001485474e35d543b342d1c7ab9c4db1c else 0)) else (if j < 267 then (if j = 265 then 0x57401580e4e05753bfd631d51edd075fbac else 0) else (if j = 267 then 0x8a00169114563623fb912a5be60f1c55fa2 else 0)))) else (if j < 330 then (if j < 281 then (if j < 270 then (if j = 268 then 0x1637e4ad92e0514f6cd4634f7ffcb3e7d2c else 0) else (if j = 270 then 0x45c86cf0d7cba55624e2cb942ffd08668ef else 0)) else (if j < 304 then (if j = 281 then 0xe9349eb3d60063d82038de7a26d4bf3599a else 0) else (if j = 304 then 0x5dc01ea12ed558f5f8c8e0d02e3cec58d9d else 0))) else (if j < 359 then (if j < 354 then (if j = 330 then 0xee6e4397ff3a908647993c3825d99b20bfb else 0) else (if j = 354 then 0x98c017a5073f3713eba93b57e3e388497f0 else 0)) else (if j < 364 then (if j = 359 then 0x333ff61c9aeb594f74c13193dd2492f8a40 else 0) else (if j < 403 then (if j = 364 then 0xf672d257ff3e13f5bbc74f7c061d3920fc0 else 0) else (if j = 403 then 0xf4ebd457e920ce86c7e62bbff3b0ec62bf2 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 353 then (if j = 203 then 0x800016c60c7264ba559b87e8a609c18d5df else 0) else (if j < 354 then (if j = 353 then 0x80001962949657086d2f902718115a8c1c1 else 0) else (if j = 354 then 0x80001759c99bdb67d64689659891768e5af else 0))) else (if j < 389 then (if j = 386 then 0x803ff5c59f9c211956195c5f199179b45ef else 0) else (if j < 406 then (if j = 389 then 0x80001ae93462979737437f9ed81e0c8b5d6 else 0) else (if j = 406 then 0x803f891ab694001cf97438ed1888afbca89 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 35 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 35 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 35 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 35 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 35 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 35 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 35 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 35 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 35 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 35 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 35 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 35 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 35 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 35 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 35 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 35 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 35 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 35 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 35 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 35 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 35 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 35 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 35 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 35 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 35 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 35 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 35. -/
theorem checked : Rows 35 36 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row035

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
