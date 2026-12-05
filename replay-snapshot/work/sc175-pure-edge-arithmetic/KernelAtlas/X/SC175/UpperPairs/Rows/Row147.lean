import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row147
private def orth (j : Nat) : Nat := (if j < 268 then (if j < 180 then (if j < 158 then (if j < 157 then (if j = 151 then 0x857cf3bbff40d6544b9944f5c87d3921fb1 else 0) else (if j = 157 then 0xf5f215949ae3de2247ff1e56ffc0a2787a5 else 0)) else (if j < 168 then (if j = 158 then 0x7e801d0133cbe4f54cbcde120eb126690f1 else 0) else (if j = 168 then 0xf032954ca8ed19e307f226d68f00cb5cfff else 0))) else (if j < 224 then (if j < 182 then (if j = 180 then 0xdbb86458f3e1957493f650d40ffce245787 else 0) else (if j = 182 then 0xddf3648109e7d8042fad3e960d650d503ff else 0)) else (if j < 225 then (if j = 224 then 0xe0b4e514dedd167413ff31938ff9015e78a else 0) else (if j < 259 then (if j = 225 then 0x863ff5e12d56b3d5177f30d9f6d74757345 else 0) else (if j = 259 then 0x72c01e194fdbe4b5481ef2ce6f9d48534d4 else 0))))) else (if j < 292 then (if j < 271 then (if j < 270 then (if j = 268 then 0x857be36fd23a57f5db7649b5e5e93633bff else 0) else (if j = 270 then 0x83bffa791e39ef54236058dad0b371587f3 else 0)) else (if j < 288 then (if j = 271 then 0x8afe24c3ff2c58a3abac3dfc0740ca4579a else 0) else (if j = 288 then 0xfaac1680e4db9aeffc613dd5becc5af51cd else 0))) else (if j < 304 then (if j < 297 then (if j = 292 then 0xee73155972da90effcc25c0e7f989be5593 else 0) else (if j = 297 then 0x88bff3dfd2341854efa7463a5628e3403d6 else 0)) else (if j < 322 then (if j = 304 then 0x8c3ff5b9524e31551bae4212b6b37f5af37 else 0) else (if j < 373 then (if j = 322 then 0xf1ad254511d5d5fffce9654eedf477dce16 else 0) else (if j = 373 then 0xe33ae4151fe655d39fff424eff99254d3c8 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j < 374 then (if j = 355 then 0x803ffc9a196498ea2119476286426774ef1 else 0) else (if j = 374 then 0x800019c1a968970952815aaa95856d996ba else 0)) else (if j < 405 then (if j = 403 then 0x803f8cc7ff5d5c325d0039ee899877c0a52 else 0) else (if j = 405 then 0x803cd438d4936b8467ffc2e117d9117f9df else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 147 orth unbiased (147 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 5 (fun d => checkPair 147 orth unbiased (147 + (256 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 147 pass both released edge tests. -/
theorem checked : Rows 147 148 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 5)] (by decide +kernel)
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
end Row147

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
