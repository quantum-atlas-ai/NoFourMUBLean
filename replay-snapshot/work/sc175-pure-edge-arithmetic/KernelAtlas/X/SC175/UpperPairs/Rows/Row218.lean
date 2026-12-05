import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row218
private def orth (j : Nat) : Nat := (if j < 255 then (if j < 241 then (if j < 232 then (if j = 219 then 0x7e7ff52bad407ae56101153755778d6d996 else 0) else (if j = 232 then 0x1af7157ffc3054ae4d08393ff44cede7181 else 0)) else (if j < 244 then (if j = 241 then 0x74fff6ffc22efae4b4e815bce59f9053996 else 0) else (if j < 246 then (if j = 244 then 0x1874f55fff28d99d51192cf806a8fcf5553 else 0) else (if j = 246 then 0x843ff62faa46f7a4651d4076e55fbf4a951 else 0)))) else (if j < 293 then (if j < 257 then (if j = 255 then 0x88fff777d33ebbc27cfb587bf467fa2852b else 0) else (if j < 262 then (if j = 257 then 0x7c3ed44bc231d45483ff3e37332d228239f else 0) else (if j = 262 then 0x2f33f587f34317dbb53644ae36611fffd54 else 0))) else (if j < 356 then (if j = 293 then 0x29f7b4a3ff3cd44d1d5b3ff7457d4af550f else 0) else (if j < 372 then (if j = 356 then 0x206f66e078f353cca59e4f556d88d5ffd37 else 0) else (if j = 372 then 0x7fbff55b9d25d63513cf42f314011c82f9d else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 365 then (if j = 333 then 0x803ffd89fc879c9611379921a721847be46 else 0) else (if j < 372 then (if j = 365 then 0x8000185620202dd62ee3771fd79a395ca97 else 0) else (if j = 372 then 0x80001941606428b82a2b7a6019ae32671de else 0))) else (if j < 393 then (if j = 379 then 0x800088033e0062ce3d065b2419ae17789ef else 0) else (if j < 401 then (if j = 393 then 0x803ffa9da9417bb362192823bbd1e1a25c7 else 0) else (if j = 401 then 0x8036389801bb23e92e63776f16a9766527f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 218 orth unbiased (218 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 218 orth unbiased (218 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 218 orth unbiased (218 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 218 orth unbiased (218 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 218 orth unbiased (218 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 218 orth unbiased (218 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 218 orth unbiased (218 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 218 orth unbiased (218 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 218 orth unbiased (218 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 218 orth unbiased (218 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 218 orth unbiased (218 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 14 (fun d => checkPair 218 orth unbiased (218 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 218 pass both released edge tests. -/
theorem checked : Rows 218 219 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row218

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
