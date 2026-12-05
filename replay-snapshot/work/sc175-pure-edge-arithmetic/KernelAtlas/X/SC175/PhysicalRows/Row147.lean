import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row147

private def orth (j : Nat) : Nat := (if j < 158 then (if j < 83 then (if j < 45 then (if j < 12 then (if j < 6 then (if j = 5 then 0x454d1e27390059c8b973b8376651274d1bb else 0) else (if j = 6 then 0x8cbff8591e58af73af8839da642f446d36f else 0)) else (if j < 22 then (if j = 12 then 0x867ff934dc45f473e381315d634767573d0 else 0) else (if j = 22 then 0x62028c592bc62c458084ddd21ffd7b6485c else 0))) else (if j < 71 then (if j < 70 then (if j = 45 then 0xfb6c674879d0da9ffcca49929d1869db696 else 0) else (if j = 70 then 0xfa7345d115dbd5dffcac4991ae1479f85e2 else 0)) else (if j < 72 then (if j = 71 then 0xf36c25f13ae0d35ffc9348506f089ae4de9 else 0) else (if j = 72 then 0x87fff46bfe42da42bb8c457768dcff2d38c else 0)))) else (if j < 122 then (if j < 104 then (if j < 94 then (if j = 83 then 0xf0358528a4e55a637bf93b17effc8a59fa6 else 0) else (if j = 94 then 0x833ff38bff3f98446f83447696bd46273f7 else 0)) else (if j < 118 then (if j = 104 then 0x847ca49bff3515d47b8d387986bd3538bc1 else 0) else (if j = 118 then 0x7efff7d111353485279546d7e3c79d48bb6 else 0))) else (if j < 151 then (if j < 145 then (if j = 122 then 0x90401cc0c7d127851509cb95df90c3790e8 else 0) else (if j = 145 then 0x803ff911283f2e848b8e60d5921ba05db88 else 0)) else (if j < 157 then (if j = 151 then 0x857cf3bbff40d6544b9944f5c87d3921fb1 else 0) else (if j = 157 then 0xf5f215949ae3de2247ff1e56ffc0a2787a5 else 0))))) else (if j < 270 then (if j < 224 then (if j < 180 then (if j < 168 then (if j = 158 then 0x7e801d0133cbe4f54cbcde120eb126690f1 else 0) else (if j = 168 then 0xf032954ca8ed19e307f226d68f00cb5cfff else 0)) else (if j < 182 then (if j = 180 then 0xdbb86458f3e1957493f650d40ffce245787 else 0) else (if j = 182 then 0xddf3648109e7d8042fad3e960d650d503ff else 0))) else (if j < 259 then (if j < 225 then (if j = 224 then 0xe0b4e514dedd167413ff31938ff9015e78a else 0) else (if j = 225 then 0x863ff5e12d56b3d5177f30d9f6d74757345 else 0)) else (if j < 268 then (if j = 259 then 0x72c01e194fdbe4b5481ef2ce6f9d48534d4 else 0) else (if j = 268 then 0x857be36fd23a57f5db7649b5e5e93633bff else 0)))) else (if j < 297 then (if j < 288 then (if j < 271 then (if j = 270 then 0x83bffa791e39ef54236058dad0b371587f3 else 0) else (if j = 271 then 0x8afe24c3ff2c58a3abac3dfc0740ca4579a else 0)) else (if j < 292 then (if j = 288 then 0xfaac1680e4db9aeffc613dd5becc5af51cd else 0) else (if j = 292 then 0xee73155972da90effcc25c0e7f989be5593 else 0))) else (if j < 322 then (if j < 304 then (if j = 297 then 0x88bff3dfd2341854efa7463a5628e3403d6 else 0) else (if j = 304 then 0x8c3ff5b9524e31551bae4212b6b37f5af37 else 0)) else (if j < 373 then (if j = 322 then 0xf1ad254511d5d5fffce9654eedf477dce16 else 0) else (if j = 373 then 0xe33ae4151fe655d39fff424eff99254d3c8 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 374 then (if j < 355 then (if j = 51 then 0x80001622b2885d887dae54ad960143a4681 else 0) else (if j = 355 then 0x803ffc9a196498ea2119476286426774ef1 else 0)) else (if j < 403 then (if j = 374 then 0x800019c1a968970952815aaa95856d996ba else 0) else (if j < 405 then (if j = 403 then 0x803f8cc7ff5d5c325d0039ee899877c0a52 else 0) else (if j = 405 then 0x803cd438d4936b8467ffc2e117d9117f9df else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 147 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 147 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 147 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 147 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 147 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 147 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 147 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 147 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 147 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 147 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 147 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 147 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 147 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 147 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 147 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 147 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 147 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 147 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 147 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 147 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 147 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 147 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 147 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 147 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 147 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 147 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 147. -/
theorem checked : Rows 147 148 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row147

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
