import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row159

private def orth (j : Nat) : Nat := (if j < 167 then (if j < 73 then (if j < 48 then (if j < 15 then (if j = 3 then 0xe30144d64ffd1fed4b65ae0fe68fad2ca7 else 0) else (if j < 28 then (if j = 15 then 0x6f401e81594d587f008bdd94458c93ed19b else 0) else (if j = 28 then 0x13f7342d60ffc97fed04511cae754ce4877 else 0))) else (if j < 52 then (if j < 50 then (if j = 48 then 0x7ebe53975d749911b3f040fff3fd3950784 else 0) else (if j = 50 then 0x2d78349b5b5c11fffcf04cbdd4612ce012d else 0)) else (if j < 61 then (if j = 52 then 0x13aee33965ffcdcf392462df5dd111e3070 else 0) else (if j = 61 then 0x89fff7bb52503bc1b9564d7fe3a7873498b else 0)))) else (if j < 129 then (if j < 87 then (if j = 73 then 0x1974950b734b575ffcaa42fbc584d1ef14c else 0) else (if j < 98 then (if j = 87 then 0x57c01fd14b3d53aed0dee898368056ea93c else 0) else (if j = 98 then 0x7d7ff4532b4c1cf38fdf47f52385588673c else 0))) else (if j < 143 then (if j < 138 then (if j = 129 then 0x867ff4131b789972ffa844fb54a1634bb7f else 0) else (if j = 138 then 0x60421ee13d48d9fe50b5d51246a086ffd5c else 0)) else (if j < 146 then (if j = 143 then 0x7efff8373c42b4e3718450ba851f5241d76 else 0) else (if j = 146 then 0x8e7ff5cb525ffb21e99150f9d3438b5cd52 else 0))))) else (if j < 257 then (if j < 216 then (if j < 173 then (if j = 167 then 0xcd4bde142c5423b31bffe18fd4e4d876b92 else 0) else (if j < 207 then (if j = 173 then 0x70801fdccf43589f30d8f4136500b7fb118 else 0) else (if j = 207 then 0xef563d507fa8f4f89454d11cffd04ee8f3 else 0))) else (if j < 241 then (if j < 232 then (if j = 216 then 0x807e247f2a551a0313ff39fa13619c73737 else 0) else (if j = 232 then 0x2df4253f0f5615bfd4f94afff4f514c197f else 0)) else (if j < 244 then (if j = 241 then 0x833ff71b464379c391673a79047b495e1a7 else 0) else (if j = 244 then 0x1c7505131d459abffcdf3afc56b909d9933 else 0)))) else (if j < 343 then (if j < 262 then (if j = 257 then 0x777f944f6a5a5b01abff3dfa943d086bf9a else 0) else (if j < 293 then (if j = 262 then 0x1f79648b7e50d6ef88cc45b655e904ffd07 else 0) else (if j = 293 then 0x2bb8f4073955d52ffd1d45fcf5a15bdb8e9 else 0))) else (if j < 356 then (if j < 346 then (if j = 343 then 0x81c01ee101481c4ea8baeb8d3574e6fc54b else 0) else (if j = 346 then 0x81001ea90c4f961ec0faee156490fce3544 else 0)) else (if j < 362 then (if j = 356 then 0x1231b3f10dfe103ee5435cd46e58f0ffcc1 else 0) else (if j = 362 then 0x4bc0bfe9712f9a1f5062e056e72001f0587 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 365 then (if j < 346 then (if j = 255 then 0x80001575a367e5dab257801499a16da5a4b else 0) else (if j = 346 then 0x800018be02abd785824972d9d971d780265 else 0)) else (if j < 372 then (if j = 365 then 0x80001869a8226ff6671c8994a785dc80ad1 else 0) else (if j < 379 then (if j = 372 then 0x800018b143466a6a42419e52e83e23a09a6 else 0) else (if j = 379 then 0x800018db2805a00d6d3271dec94e057b20a else 0)))) else (if j < 394 then (if j < 393 then (if j = 385 then 0x8037e3165085c01dbb64a652a6a28ec34fb else 0) else (if j = 393 then 0x803ffad60e49b81196315a181a8db9cd586 else 0)) else (if j < 398 then (if j = 394 then 0x803ffb8ab071d2f8b54b5fdd87f2c1881cb else 0) else (if j < 401 then (if j = 398 then 0x800018917292d9cc4d708e1399219fa7a0a else 0) else (if j = 401 then 0x803a58e001c822e8067883e7469906806cf else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 159 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 159 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 159 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 159 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 159 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 159 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 159 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 159 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 159 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 159 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 159 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 159 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 159 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 159 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 159 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 159 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 159 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 159 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 159 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 159 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 159 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 159 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 159 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 159 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 159 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 159 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 159. -/
theorem checked : Rows 159 160 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row159

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
