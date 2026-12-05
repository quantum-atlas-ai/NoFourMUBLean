import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row136
private def orth (j : Nat) : Nat := (if j < 259 then (if j < 178 then (if j < 157 then (if j < 151 then (if j = 141 then 0x89fffe5d534f550e2500d09b26788ae195e else 0) else (if j = 151 then 0x2e3a546b843e147ffd2446bca5c90bf20d7 else 0)) else (if j < 158 then (if j = 157 then 0x843ff59947efd51e24b94fa1ce1d26c94d4 else 0) else (if j < 168 then (if j = 158 then 0x1db61793893aba01e59045fff41b984a922 else 0) else (if j = 168 then 0x82bff47943f74eeeed1959202e593fd3477 else 0)))) else (if j < 182 then (if j < 180 then (if j = 178 then 0x897fff61073a181ef4fae718e6287bf3505 else 0) else (if j = 180 then 0x7d3e2434d8f810ce858e5bd46e50f5ffcc3 else 0)) else (if j < 224 then (if j = 182 then 0x7e7ff39d31f88d1ec98469195e0937ec05f else 0) else (if j < 236 then (if j = 224 then 0x7ffff49106eb4d8f1d8949d61f1540e54de else 0) else (if j = 236 then 0x94fffea5243addde50d6e1d086d4acf4d3d else 0))))) else (if j < 297 then (if j < 267 then (if j < 265 then (if j = 259 then 0x14b716ab9335ff62915329bff36b7f5c591 else 0) else (if j = 265 then 0x5380c5336f425a4267ff2afb13e54e7a375 else 0)) else (if j < 268 then (if j = 267 then 0x7a7ffee0d94d936ec950ef17f4c907ea4e3 else 0) else (if j < 271 then (if j = 268 then 0x27f7036b4b54529ffd635bbd24bd4fdccce else 0) else (if j = 271 then 0x403575a30b45d55f993a4dfff53524b797a else 0)))) else (if j < 353 then (if j < 321 then (if j = 297 then 0x33f774b72f4f140fd93358fff44506c8567 else 0) else (if j = 321 then 0x83befee0e04519de5d20e410c5fcf2ffcf5 else 0)) else (if j < 359 then (if j = 353 then 0x89bffe011c4999bea8f9e9943528fee094c else 0) else (if j < 373 then (if j = 359 then 0x317d057bc33e93bfa0c23af985f0cbffd37 else 0) else (if j = 373 then 0x7a7ff480f9e7cf9e85af5c110e1122fd4e6 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 374 then (if j < 353 then (if j < 327 then (if j = 151 then 0x800019419b725ff7be5d8dd7e901e87ce2f else 0) else (if j = 327 then 0x803d3ba1bf693ff119705d8e8893e399536 else 0)) else (if j < 354 then (if j = 353 then 0x800017aa849cdcb5c9e16aa0d9260373a30 else 0) else (if j = 354 then 0x800015f98e9c646586dc6a9a5952457d223 else 0))) else (if j < 404 then (if j < 397 then (if j = 374 then 0x80001ba13b92545949fd9a5609418194e13 else 0) else (if j = 397 then 0x803ff68a987d5e6add346b1acbd5c29f175 else 0)) else (if j < 405 then (if j = 404 then 0x803ff4b9fa765d598ac8bc1a96e17fa01b1 else 0) else (if j = 405 then 0x803ff820f3c49225ab6669a74792eb85103 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 136 orth unbiased (136 + (256 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 136 pass both released edge tests. -/
theorem checked : Rows 136 137 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window256
end Row136

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
