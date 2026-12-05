import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row292

private def orth (j : Nat) : Nat := (if j < 177 then (if j < 84 then (if j < 59 then (if j < 14 then (if j < 2 then (if j = 0 then 0x24b3c59cefffcfee012d5cdebd58e0e94c6 else 0) else (if j = 2 then 0x720015dfca29d7ee84fa283c9624f8ea56d else 0)) else (if j < 58 then (if j = 14 then 0xd6b4b41793361604c7ff3ff842596790f3d else 0) else (if j = 58 then 0xe7b3a43bbf41566327ff353cd3f8f16d3bb else 0))) else (if j < 75 then (if j < 67 then (if j = 59 then 0x49c10dc8295623ce852ff807844d91ffd05 else 0) else (if j = 67 then 0x7741757be643958ddcdf3ef6951cf5ffd61 else 0)) else (if j < 77 then (if j = 75 then 0x47822d14ed51a67df8a4cecb96d4edffd6c else 0) else (if j = 77 then 0x8200162f8d4476355d1d24b555c34c6a9b3 else 0)))) else (if j < 128 then (if j < 117 then (if j < 97 then (if j = 84 then 0x313d0748d7ffd4be24843226de28d2d6916 else 0) else (if j = 97 then 0xb281a8efa042b85274f94cfff453c61f178 else 0)) else (if j < 124 then (if j = 117 then 0x5d801e68aa4e5d1e4d20e314b610e0f18ff else 0) else (if j = 124 then 0x6a801c59375e9e0ddce2c116566ce1e1d93 else 0))) else (if j < 155 then (if j < 147 then (if j = 128 then 0x327996ed1fffd04d9cbd56a73c4507d88b8 else 0) else (if j = 147 then 0x11f315c0e7f989be559355972da90effcc2 else 0)) else (if j < 160 then (if j = 155 then 0x8f4017ebb437f4c4311a3a39b5af9746962 else 0) else (if j < 169 then (if j = 160 then 0x6e80153bcb42d45dd52238f9a55d3bec141 else 0) else (if j = 169 then 0xea372347ba42d6341fff427d42a13771b7e else 0)))))) else (if j < 251 then (if j < 229 then (if j < 200 then (if j < 191 then (if j = 177 then 0x87c016cbbb44b983e0f127799483a561181 else 0) else (if j = 191 then 0x95c0184fb524f78570d1133b86933f4c5e8 else 0)) else (if j < 204 then (if j = 200 then 0x7e401d51135c182e0127d4dd6598d8d2550 else 0) else (if j = 204 then 0xdff034878e4694c3b3ff347d73555c70367 else 0))) else (if j < 235 then (if j < 231 then (if j = 229 then 0x2935562cadffd4be14f8471e5eb8b2de526 else 0) else (if j = 231 then 0xedefe2d3b05b92143bff46bed2117f64766 else 0)) else (if j < 237 then (if j = 235 then 0xcc390547821c598493ff3772839d18a037b else 0) else (if j < 250 then (if j = 237 then 0x87001633c63319fe04c23638b5f4aef05b2 else 0) else (if j = 250 then 0x63829643eb36582d54d630b3c684f3ffd6f else 0))))) else (if j < 337 then (if j < 279 then (if j < 266 then (if j = 251 then 0x407966e926ffd4cd408458ec2c60d8c74cf else 0) else (if j = 266 then 0x8b4014f3b53e555ed10c403e048d06e5163 else 0)) else (if j < 302 then (if j = 279 then 0x7d001607ab51b523c14c427664c79e65d2b else 0) else (if j = 302 then 0x14f4357ca1ffd07e6d5f45d56f70b8f951a else 0))) else (if j < 366 then (if j < 358 then (if j = 337 then 0xa0c117e3a7573821dd0d613a53afff2d937 else 0) else (if j = 358 then 0xacc03927b52133e48120383ff61f5a2919c else 0)) else (if j < 384 then (if j = 366 then 0xd575151f8a35546453ff30f623416d8837e else 0) else (if j < 388 then (if j = 384 then 0xbef89543461a18e5dbff3e6f72998aaff20 else 0) else (if j = 388 then 0x920016239c32d7af10d3303fe540ecd99a1 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 398 then (if j < 348 then (if j = 339 then 0x800019927f6fdb75265e7222e7b60263e8c else 0) else (if j = 348 then 0x800015ea415deb46da645f24e8ae3461651 else 0)) else (if j < 404 then (if j = 398 then 0x803ffd34f174241cf8734c67d69f1b61e09 else 0) else (if j = 404 then 0x803d375950f5870a12103564fffdd03de15 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 292 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 292 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 292 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 292 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 292 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 292 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 292 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 292 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 292 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 292 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 292 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 292 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 292 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 292 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 292 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 292 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 292 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 292 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 292 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 292 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 292 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 292 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 292 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 292 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 292 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 292 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 292. -/
theorem checked : Rows 292 293 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row292

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
