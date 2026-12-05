import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row280

private def orth (j : Nat) : Nat := (if j < 148 then (if j < 101 then (if j < 74 then (if j < 48 then (if j = 8 then 0xc7b431bff4f5742c3db3cffd3c8cb61bcd else 0) else (if j < 61 then (if j = 48 then 0xf6f043f8efffcbae99b362555edd07f947f else 0) else (if j = 61 then 0x8f401d9d433e1ebe60dbd6d456a8c2e3567 else 0))) else (if j < 81 then (if j = 74 then 0x5dc0154f843f132f95164abdc560d8e353d else 0) else (if j < 98 then (if j = 81 then 0x79c015a7c53d544ec8e64138f608cafbd32 else 0) else (if j = 98 then 0xdd758530f2ffd2ce64fe501feebcdade4c1 else 0)))) else (if j < 133 then (if j < 108 then (if j = 101 then 0x5a401773ab36b8a275784afc24bfc3488fe else 0) else (if j < 129 then (if j = 108 then 0x91401ec4993b9b0ec167fed255412fee4a8 else 0) else (if j = 129 then 0xea2e84cceaffcdde796a571cae0105f647d else 0))) else (if j < 140 then (if j < 137 then (if j = 133 then 0x6ec1c58f5d2d963fd533423ff620f6d3d2d else 0) else (if j = 137 then 0x6e4014ff95460fefa52c4cbe24d925e84f0 else 0)) else (if j < 143 then (if j = 140 then 0x5482d7079139fb3211903efff43b8153d28 else 0) else (if j = 143 then 0x94001eb10f36db4e5d1fe49656bcbaeb8f1 else 0))))) else (if j < 242 then (if j < 219 then (if j < 153 then (if j = 148 then 0x8b401573aa3a93deb9244379064d0bf18fe else 0) else (if j < 216 then (if j = 153 then 0x243c555bc133d76297ff2379849106717ed else 0) else (if j = 216 then 0xfaf4f4e0adffccafc1633797ffdceefdcc8 else 0))) else (if j < 227 then (if j = 219 then 0x6f001d99114656aed152f21ad4c515cf109 else 0) else (if j < 241 then (if j = 227 then 0x60c015b78840b98319ac3dfc84576468127 else 0) else (if j = 241 then 0x8ac01db50839dd7e812ef39325c117d9913 else 0)))) else (if j < 317 then (if j < 249 then (if j = 242 then 0x44c2f8af9424b9b2a96a42bff50f9935545 else 0) else (if j < 257 then (if j = 249 then 0x83801433c13b94fe8d5358b7e5bcf5fccc9 else 0) else (if j = 257 then 0xdf7504b922ffcf9e512363deee1d12dd476 else 0))) else (if j < 347 then (if j < 334 then (if j = 317 then 0xf52e8444a5ffcfbee1994c53ef7ccbfe4ef else 0) else (if j = 334 then 0x157722d3b6541863b7d3463ff2e9536b72f else 0)) else (if j < 363 then (if j = 347 then 0x197743f7bf465742e3ff323f3381276df87 else 0) else (if j = 363 then 0x5b4434df2541d4dfe957557ff53928c3529 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 339 then (if j < 108 then (if j < 74 then (if j = 48 then 0x80001752a3691f675a187822a8ca0b6edfd else 0) else (if j < 98 then (if j = 74 then 0x800017d1bf9de6e635da7999ba862078ddb else 0) else (if j = 98 then 0x80001931e777269651f37f9e98a1f579218 else 0))) else (if j < 216 then (if j < 140 then (if j = 108 then 0x800018ba1a88d897b21f61612a69ce7a218 else 0) else (if j = 140 then 0x80001792078b9ce895f37c99faad898f5fe else 0)) else (if j < 241 then (if j = 216 then 0x8000196e68775e66cdc780e24892116f5e7 else 0) else (if j = 241 then 0x8000180e64905c7665f85ce36a65d57361b else 0)))) else (if j < 378 then (if j < 348 then (if j < 347 then (if j = 339 then 0x803ff82da2af1519060462a838094a7aabc else 0) else (if j = 347 then 0x800018b2067e9eb8c1b981da7abdee8699b else 0)) else (if j < 360 then (if j = 348 then 0x803ff9cd4728ebda8e436463f87ef672153 else 0) else (if j = 360 then 0x800018d93688e7189dd9889a9a061d8757b else 0))) else (if j < 401 then (if j < 394 then (if j = 378 then 0x80001a55c89ee216ed4c841c4a9e13715ae else 0) else (if j = 394 then 0x803ff80f328166c4f91cb25ab79d51ae19b else 0)) else (if j < 402 then (if j = 401 then 0x803ff73da17f6634571a565efb49ddb0946 else 0) else (if j = 402 then 0x80001416d28ed4ebe9a562a419722c8d578 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 280 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 280 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 280 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 280 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 280 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 280 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 280 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 280 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 280 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 280 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 280 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 280 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 280 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 280 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 280 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 280 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 280 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 280 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 280 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 280 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 280 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 280 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 280 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 280 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 280 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 280 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 280. -/
theorem checked : Rows 280 281 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row280

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
