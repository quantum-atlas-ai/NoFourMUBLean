import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row258

private def orth (j : Nat) : Nat := (if j < 178 then (if j < 70 then (if j < 45 then (if j < 7 then (if j = 4 then 0xe72cfeb4dcffd6b450f9d9126dda155d475 else 0) else (if j = 7 then 0xe7334f455644fa2574c8ffcdc5cf884351d else 0)) else (if j < 46 then (if j = 45 then 0x75801e620b42522d74d5f68f1644d2dd55d else 0) else (if j < 62 then (if j = 46 then 0xd3387ffcf95236a54106e5d1944bcd53124 else 0) else (if j = 62 then 0x83bff33da94775e4afe28193342f4a3bb85 else 0)))) else (if j < 100 then (if j < 71 then (if j = 70 then 0x8b001ecdad3192fe850ae5cb565d42eed20 else 0) else (if j < 80 then (if j = 71 then 0x78401f59914314bd78e5db0df4d165eb56e else 0) else (if j = 80 then 0xee680e052effd59558a4de4f4d7e29564b2 else 0))) else (if j < 111 then (if j = 100 then 0xec31bebcd9ffcfe47160fb904ecd55530ba else 0) else (if j < 141 then (if j = 111 then 0xf6ed9ef12cffce54c104ed4d4f8d79478fc else 0) else (if j = 141 then 0xce332ffd564d6ce5cd36b492a54ff152d75 else 0))))) else (if j < 267 then (if j < 236 then (if j < 203 then (if j = 178 then 0xe033bffd65427405bce4d8d2361bea3812a else 0) else (if j = 203 then 0xf0f36f3cf1ffd254f8dee311eee9c6464be else 0)) else (if j < 261 then (if j = 236 then 0xe56f8ffd8d3ab0e5f4ffc9ce163bef42571 else 0) else (if j < 265 then (if j = 261 then 0x907df3b9de2932a59fff9915c44f4331725 else 0) else (if j = 265 then 0xe92a8e2104ffd2c49125f00f8d6dd65e89c else 0)))) else (if j < 321 then (if j < 288 then (if j = 267 then 0xe57abffd433f7aa4acecfecfe573b6468db else 0) else (if j < 291 then (if j = 288 then 0x64801eb9df400dcdcd24ef53854ccef311e else 0) else (if j = 291 then 0x867ff2159b50f59557ef5f93a4c7b530b9e else 0))) else (if j < 353 then (if j = 321 then 0xeef49ffd8f38f5c584d2e68db6b3ca36d39 else 0) else (if j < 354 then (if j = 353 then 0xe6b4effd4c47b62500f6e24db4dff24c941 else 0) else (if j = 354 then 0xd1f6fffd4b4772451131cd9504e7f6530fe else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 322 then (if j < 141 then (if j < 80 then (if j = 70 then 0x800016c9fa8660e77e4d881daa818a63251 else 0) else (if j = 80 then 0x8000172e9b6698a91e2f8e59e965357daa5 else 0)) else (if j < 203 then (if j = 141 then 0x800013de539b23171e52919c7af0f17f249 else 0) else (if j < 297 then (if j = 203 then 0x800015b23265e2897e45825cf8998182e77 else 0) else (if j = 297 then 0x800018f1c295dcc6d22b9d56fa3d4f7da49 else 0)))) else (if j < 379 then (if j < 324 then (if j = 322 then 0x800014e20f99e506ea497b9e5a35d05f255 else 0) else (if j < 359 then (if j = 324 then 0x80001a69f874a69559de851b87aded85a46 else 0) else (if j = 359 then 0x80001b414788dd287dd5b6d79a4cf483a17 else 0))) else (if j < 381 then (if j = 379 then 0x803fffe6f73318b800b9f6cb2b48f05a249 else 0) else (if j < 391 then (if j = 381 then 0x80001a56448f1867d1719ade6a3d2d8b5c7 else 0) else (if j = 391 then 0x803fff394d2b6025dac0ec26173ce8a709b else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 258 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 258 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 258 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 258 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 258 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 258 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 258 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 258 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 258 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 258 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 258 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 258 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 258 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 258 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 258 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 258 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 258 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 258 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 258 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 258 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 258 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 258 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 258 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 258 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 258 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 258 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 258. -/
theorem checked : Rows 258 259 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row258

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
