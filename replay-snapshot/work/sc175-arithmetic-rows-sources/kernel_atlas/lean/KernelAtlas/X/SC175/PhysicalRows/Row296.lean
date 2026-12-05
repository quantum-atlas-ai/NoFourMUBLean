import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row296

private def orth (j : Nat) : Nat := (if j < 140 then (if j < 39 then (if j < 28 then (if j < 20 then (if j = 10 then 0x813ff46b6347fea5e50156bec4c76d3f120 else 0) else (if j = 20 then 0x33b3dc7182497f84a11dffcfa52f2b55d39 else 0)) else (if j < 34 then (if j = 28 then 0x52415dbd2fffcb66491ce1c9edd633508f0 else 0) else (if j < 37 then (if j = 34 then 0x80fff4276336fb47951f3eb6d53bf737177 else 0) else (if j = 37 then 0x847ff4477c48fbd678f6497af463b23a17a else 0)))) else (if j < 98 then (if j < 48 then (if j = 39 then 0x37f61c659c44fff49914fcd0269b2b4392c else 0) else (if j = 48 then 0x74bff4c16f2cbf134bec840c527397523af else 0)) else (if j < 101 then (if j = 98 then 0x6dfe543541537c02c7f463d3e1dbff4ef84 else 0) else (if j < 129 then (if j = 101 then 0x22b85eb96d387ff3fd06f10e84dff73dd2f else 0) else (if j = 129 then 0x7e3e84ed48313bc3ffff7dd471ffab42b8e else 0))))) else (if j < 242 then (if j < 207 then (if j < 148 then (if j = 140 then 0x28b9be9588343ff3f907f10b04c7d94c94f else 0) else (if j = 148 then 0x1f729d1a2767001e615ffed504bd21e74c8 else 0)) else (if j < 216 then (if j = 207 then 0x6fc01d75a2fa4606651fe1869f31d748d4b else 0) else (if j < 227 then (if j = 216 then 0x737ff4a15f42bc534fd76712c283bf54389 else 0) else (if j = 227 then 0x28777d6d6a43fff41d25f450849b8655925 else 0)))) else (if j < 300 then (if j < 257 then (if j = 242 then 0x33fa8e61a130bff4ccd3f44bc5fbc53455e else 0) else (if j < 285 then (if j = 257 then 0x72fff399544ffea2dfe65f4d72fbee4d3cc else 0) else (if j = 285 then 0x7bfff53f7e44fd94c51572b944939328d48 else 0))) else (if j < 372 then (if j = 300 then 0x89bff5b73f2b7dc6d91553b656b3882e161 else 0) else (if j < 403 then (if j = 372 then 0x7cbed31d3b4e3c1417ff5913533bff3b3af else 0) else (if j = 403 then 0x46da6acebbc11fc00591c78c88ae209cd5c else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 356 then (if j < 162 then (if j < 39 then (if j < 37 then (if j = 10 then 0x800017061f9058c7b6675e1318fe5f85aa2 else 0) else (if j = 37 then 0x800018c5f590dcd712066754c8e64c84e7f else 0)) else (if j < 48 then (if j = 39 then 0x80001881bf801439c26e435c07fe658c69d else 0) else (if j < 129 then (if j = 48 then 0x800016ce599598e93dc1549d19d2567e21b else 0) else (if j = 129 then 0x80001779fb93db99e9a5541b4a1e567d62a else 0)))) else (if j < 249 then (if j < 207 then (if j = 162 then 0x803ff92e0e75d7eaa5a94926370f0a5a245 else 0) else (if j < 216 then (if j = 207 then 0x80001716457b20c89dd84e5d56fa9484e8d else 0) else (if j = 216 then 0x8000197a219798a8bd6a611b09da338121f else 0))) else (if j < 285 then (if j = 249 then 0x800016254d932b68361a5117f95ec65caad else 0) else (if j < 317 then (if j = 285 then 0x800015fda6a4d9a9366253d328ce5694aa4 else 0) else (if j = 317 then 0x8000172e30b9d8ca29085adf7ade077c5f0 else 0))))) else (if j < 390 then (if j < 365 then (if j < 363 then (if j = 356 then 0x800015ba506923b9d5ee4b1f9696968b673 else 0) else (if j = 363 then 0x8000154a3c8e68c5266340dcf8ded45f2a6 else 0)) else (if j < 386 then (if j = 365 then 0x8000169e2c4929b82e6458e356a65186656 else 0) else (if j < 389 then (if j = 386 then 0x80001881b4b25ec73da88265a711cc75239 else 0) else (if j = 389 then 0x803ff7a53624347b323e3d531b8f6423307 else 0)))) else (if j < 401 then (if j < 392 then (if j = 390 then 0x803ff6fdd2a6288681ae8e993ae6614d9e3 else 0) else (if j < 393 then (if j = 392 then 0x803ffb01686f8d79fac4552d06f2da599e0 else 0) else (if j = 393 then 0x803ff839e564ef34fe48925b1bce26539a0 else 0))) else (if j < 406 then (if j = 401 then 0x803ff6f17cca4fe98a3f68955636b6736f9 else 0) else (if j < 407 then (if j = 406 then 0x803ca6d575ffcbb979be425deffe2c431e2 else 0) else (if j = 407 then 0x80001912937398bba0e79a9f6711a765e9c else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 296 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 296 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 296 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 296 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 296 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 296 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 296 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 296 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 296 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 296 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 296 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 296 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 296 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 296 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 296 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 296 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 296 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 296 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 296 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 296 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 296 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 296 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 296 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 296 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 296 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 296 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 296. -/
theorem checked : Rows 296 297 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row296

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
