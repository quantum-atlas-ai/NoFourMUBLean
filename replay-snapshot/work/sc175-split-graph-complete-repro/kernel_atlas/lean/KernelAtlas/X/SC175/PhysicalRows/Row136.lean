import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row136

private def orth (j : Nat) : Nat := (if j < 168 then (if j < 100 then (if j < 72 then (if j < 22 then (if j < 7 then (if j = 4 then 0x73c014cf726757920bc3377a94b12c56bc6 else 0) else (if j = 7 then 0x88bffee4c9401acf4102ff1194b108e9912 else 0)) else (if j < 46 then (if j = 22 then 0x6fc2543bf393f01f9a02f7ff353af6d10d else 0) else (if j = 46 then 0x827ffe31305092cf0116e95e1480c6d1550 else 0))) else (if j < 83 then (if j < 80 then (if j = 72 then 0x36fb956b683c94bffd024a7e2530bbe1968 else 0) else (if j = 80 then 0x57c10427655fd982a3d2363ff3a57261b49 else 0)) else (if j < 94 then (if j = 83 then 0x82bff4bd07ffd2debcee579e5e34d9ecca3 else 0) else (if j = 94 then 0x21fb545fa64b109ffd0f537b4484eefc8ff else 0)))) else (if j < 141 then (if j < 111 then (if j < 104 then (if j = 100 then 0x60c0155b43455ca387a7403474792d8435d else 0) else (if j = 104 then 0x2cb6451b4d4f115ffd1c44bfe50956d1912 else 0)) else (if j < 122 then (if j = 111 then 0x500013576c57dad3fbb649fa03296a78b23 else 0) else (if j = 122 then 0x17b3b707835a7af0618d5ebc2357ff434e3 else 0))) else (if j < 157 then (if j < 151 then (if j = 141 then 0x89fffe5d534f550e2500d09b26788ae195e else 0) else (if j = 151 then 0x2e3a546b843e147ffd2446bca5c90bf20d7 else 0)) else (if j < 158 then (if j = 157 then 0x843ff59947efd51e24b94fa1ce1d26c94d4 else 0) else (if j = 158 then 0x1db61793893aba01e59045fff41b984a922 else 0))))) else (if j < 267 then (if j < 224 then (if j < 180 then (if j < 178 then (if j = 168 then 0x82bff47943f74eeeed1959202e593fd3477 else 0) else (if j = 178 then 0x897fff61073a181ef4fae718e6287bf3505 else 0)) else (if j < 182 then (if j = 180 then 0x7d3e2434d8f810ce858e5bd46e50f5ffcc3 else 0) else (if j = 182 then 0x7e7ff39d31f88d1ec98469195e0937ec05f else 0))) else (if j < 259 then (if j < 236 then (if j = 224 then 0x7ffff49106eb4d8f1d8949d61f1540e54de else 0) else (if j = 236 then 0x94fffea5243addde50d6e1d086d4acf4d3d else 0)) else (if j < 265 then (if j = 259 then 0x14b716ab9335ff62915329bff36b7f5c591 else 0) else (if j = 265 then 0x5380c5336f425a4267ff2afb13e54e7a375 else 0)))) else (if j < 321 then (if j < 271 then (if j < 268 then (if j = 267 then 0x7a7ffee0d94d936ec950ef17f4c907ea4e3 else 0) else (if j = 268 then 0x27f7036b4b54529ffd635bbd24bd4fdccce else 0)) else (if j < 297 then (if j = 271 then 0x403575a30b45d55f993a4dfff53524b797a else 0) else (if j = 297 then 0x33f774b72f4f140fd93358fff44506c8567 else 0))) else (if j < 359 then (if j < 353 then (if j = 321 then 0x83befee0e04519de5d20e410c5fcf2ffcf5 else 0) else (if j = 353 then 0x89bffe011c4999bea8f9e9943528fee094c else 0)) else (if j < 373 then (if j = 359 then 0x317d057bc33e93bfa0c23af985f0cbffd37 else 0) else (if j = 373 then 0x7a7ff480f9e7cf9e85af5c110e1122fd4e6 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 374 then (if j < 353 then (if j < 327 then (if j = 151 then 0x800019419b725ff7be5d8dd7e901e87ce2f else 0) else (if j = 327 then 0x803d3ba1bf693ff119705d8e8893e399536 else 0)) else (if j < 354 then (if j = 353 then 0x800017aa849cdcb5c9e16aa0d9260373a30 else 0) else (if j = 354 then 0x800015f98e9c646586dc6a9a5952457d223 else 0))) else (if j < 404 then (if j < 397 then (if j = 374 then 0x80001ba13b92545949fd9a5609418194e13 else 0) else (if j = 397 then 0x803ff68a987d5e6add346b1acbd5c29f175 else 0)) else (if j < 405 then (if j = 404 then 0x803ff4b9fa765d598ac8bc1a96e17fa01b1 else 0) else (if j = 405 then 0x803ff820f3c49225ab6669a74792eb85103 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 136 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 136 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 136 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 136 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 136 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 136 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 136 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 136 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 136 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 136 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 136 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 136 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 136 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 136 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 136 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 136 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 136 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 136 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 136 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 136 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 136 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 136 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 136 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 136 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 136 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 136 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 136. -/
theorem checked : Rows 136 137 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row136

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
