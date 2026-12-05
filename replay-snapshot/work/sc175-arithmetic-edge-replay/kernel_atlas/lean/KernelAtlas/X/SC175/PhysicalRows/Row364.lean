import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row364

private def orth (j : Nat) : Nat := (if j < 190 then (if j < 97 then (if j < 35 then (if j < 16 then (if j = 14 then 0x7c3ff574afe110ceb1b741562ef50cf2d03 else 0) else (if j < 25 then (if j = 16 then 0x21b8f4c3d842cc2ffd2d3fbf744d3df98d6 else 0) else (if j = 25 then 0x8780172fa64739c189754f7b93aff7564d0 else 0))) else (if j < 58 then (if j < 43 then (if j = 35 then 0x9f2d4f7c061d3920fc0257ff3e13f5bbc7 else 0) else (if j = 43 then 0x14b675a7e9378e4fe0f5393ff43cdaf954e else 0)) else (if j < 77 then (if j = 58 then 0x843ff53ce5f04dae81905bd9ede917f9c7b else 0) else (if j = 77 then 0x82fffdb4d954925f117ef25ce3e533dd0c9 else 0)))) else (if j < 150 then (if j < 109 then (if j = 97 then 0x707ffdf91e4b995eb4f5d619a5ecc2ec520 else 0) else (if j < 149 then (if j = 109 then 0x2b7365576f3d918f8d4a477ff48928d6142 else 0) else (if j = 149 then 0x73652bc62e17437be720faf359348ff85 else 0))) else (if j < 163 then (if j < 155 then (if j = 150 then 0x6180171f92327d12b5602cbfb3afa458d61 else 0) else (if j = 155 then 0x82fffe3d0f47955ead44e6dbc5bce2e18d2 else 0)) else (if j < 169 then (if j = 163 then 0x6340155787467ad2d5a93a3be3bf8974113 else 0) else (if j = 169 then 0x78fe15749af0915e619c4d57be64e9ffccf else 0))))) else (if j < 287 then (if j < 210 then (if j < 191 then (if j = 190 then 0x1d37051bbf2ed0dffd3439ff7548fff190b else 0) else (if j < 204 then (if j = 191 then 0x82bffe40b6421a9f1d41fc12f4c525ee8d1 else 0) else (if j = 204 then 0x813ff5a0e2d48c2e560d4d930e0944fbce5 else 0))) else (if j < 235 then (if j < 231 then (if j = 210 then 0x17b4f60bb2629462d34835b5b59cf45d3ff else 0) else (if j = 231 then 0x857e24f8b0e68dde5e044ed20ea916ffce6 else 0)) else (if j < 245 then (if j = 235 then 0x7d7ff5bd08f2107ecd074c621e1122e0c86 else 0) else (if j = 245 then 0x690226b799407ca175923abff387a565cfb else 0)))) else (if j < 336 then (if j < 299 then (if j < 289 then (if j = 287 then 0x7500175b9a2cb6d3619a3efd94f7765c109 else 0) else (if j = 289 then 0x327684efdb4dcdde1d4e51b594fd3effce5 else 0)) else (if j < 325 then (if j = 299 then 0x26b4a503e839d29e4d35467705c8eeffd19 else 0) else (if j = 325 then 0x277a646bd3430cfffd394e3f73a906f7504 else 0))) else (if j < 371 then (if j < 358 then (if j = 336 then 0x804097db9f30b9321d8f44bff44fae534e2 else 0) else (if j = 358 then 0x753ffeacda47985eb52ae39615c4defc0d2 else 0)) else (if j < 384 then (if j = 371 then 0x3536d5274c4d4f4ffd434dbf84117dcc120 else 0) else (if j = 384 then 0x73fff5d8bfe7919f4d42321dfef91ce38f1 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j < 191 then (if j < 77 then (if j < 25 then (if j = 14 then 0x800018ea807f6146b5887e25575e777b178 else 0) else (if j = 25 then 0x800016b1aa7e22298a2e6e1c99e1d29e9bb else 0)) else (if j < 155 then (if j = 77 then 0x800017fdca9c1e466e4858e009de4d87dba else 0) else (if j = 155 then 0x8000166e228024e696505b21594e80819a6 else 0))) else (if j < 344 then (if j < 255 then (if j = 191 then 0x800018f6898018f805aa6264291232829b6 else 0) else (if j = 255 then 0x803ff42e935eb914da21ab9c978540c1962 else 0)) else (if j < 348 then (if j = 344 then 0x800016a1c96363caee0b8c58d85e4fa793f else 0) else (if j = 348 then 0x803ff8f5bc12f66886359365267292b2869 else 0)))) else (if j < 390 then (if j < 384 then (if j < 372 then (if j = 365 then 0x803ff7515a5b289a0e596d2bf6997e7ba7b else 0) else (if j = 372 then 0x803ff852172b26952f7558209c41c9b00fd else 0)) else (if j < 389 then (if j = 384 then 0x80001a0ddd7f65a5d1d686a197266981994 else 0) else (if j = 389 then 0x800018f1fa601aa95e4968e1a906458f181 else 0))) else (if j < 402 then (if j < 391 then (if j = 390 then 0x800019c1a1b1e107e51e825c4a123c7f576 else 0) else (if j = 391 then 0x803ff62d922aa2ef463ab21326720ff9476 else 0)) else (if j < 405 then (if j = 402 then 0x803bd37fff9c8fc839a688b5748ac66410f else 0) else (if j = 405 then 0x8037b525538e5e1533ff7217b6f1487ffb9 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 364 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 364 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 364 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 364 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 364 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 364 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 364 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 364 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 364 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 364 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 364 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 364 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 364 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 364 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 364 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 364 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 364 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 364 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 364 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 364 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 364 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 364 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 364 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 364 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 364 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 364 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 364. -/
theorem checked : Rows 364 365 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row364

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
