import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row360

private def orth (j : Nat) : Nat := (if j < 174 then (if j < 120 then (if j < 85 then (if j < 23 then (if j = 11 then 0xcc39144973db0fd44fff560f3ffd2645f79 else 0) else (if j < 29 then (if j = 23 then 0x9d0015a975367d729fca2f0df643b04b7f7 else 0) else (if j = 29 then 0xdcb9d3476e45d0178bc64a36e4b9902b7ff else 0))) else (if j < 86 then (if j = 85 then 0xdb39a4c545e891a33bff49939ec8ff40bee else 0) else (if j < 116 then (if j = 86 then 0x99c015a54b293fb3a7c4340ff5cbef393ed else 0) else (if j = 116 then 0x77bffe2973dc187580adebcbfedd514d954 else 0)))) else (if j < 135 then (if j < 132 then (if j = 120 then 0xba4525453940bff2efba1a14474b95453da else 0) else (if j < 134 then (if j = 132 then 0xf8760453bd310df63bfe303f4525462fbff else 0) else (if j = 134 then 0xdbba9493173092988fb645bb62494557fff else 0))) else (if j < 152 then (if j = 135 then 0xc8f953dd8de04d34bff9514afffd5f49788 else 0) else (if j < 156 then (if j = 152 then 0x7f7ff55650e2d07e1c414294ef5d13fbcce else 0) else (if j = 156 then 0x707fff118de38f95c8b6ef4a1d5d3144209 else 0))))) else (if j < 256 then (if j < 215 then (if j < 196 then (if j = 174 then 0xb283a3a1853b7ff4339a295127ff833b7da else 0) else (if j < 209 then (if j = 196 then 0xee7665af5e305225cfe138fff5050252393 else 0) else (if j = 209 then 0x79bffdd558e21595a0e9ea8fdd193e42dc9 else 0))) else (if j < 221 then (if j = 215 then 0xd97954ad57e20f440bff3f8fdf95345379f else 0) else (if j < 248 then (if j = 221 then 0x81fff5a5c4dcd0debca35c0b4f30fce0593 else 0) else (if j = 248 then 0xc9bc03a979f1cb252fd9500bee8989363ff else 0)))) else (if j < 307 then (if j < 278 then (if j = 256 then 0x767ff51a39dc4d4e809b624b3ff513e5d1d else 0) else (if j < 284 then (if j = 278 then 0xc9b9d44578ea906467ad51916d65563dbff else 0) else (if j = 284 then 0xa7c3f649773e7bf3476d2e5655776747fff else 0))) else (if j < 335 then (if j < 311 then (if j = 307 then 0xd1f8b42175f20f9403c2438dbe3d5e4afff else 0) else (if j = 311 then 0xba43935d6a4a3ff387b61a51d8db8e4b789 else 0)) else (if j < 380 then (if j = 335 then 0x793fff9932e61584f0bbe84afec0df545cf else 0) else (if j = 380 then 0x934014758f33bbe453b53fcc575ba7443af else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 280 then (if j < 156 then (if j < 85 then (if j < 23 then (if j = 11 then 0x800017d5cb8425e9916e845805dab18ce15 else 0) else (if j = 23 then 0x800018ee388f59b7c9c292d977263686a05 else 0)) else (if j < 132 then (if j = 85 then 0x80001885806a6b5959ab8cd5162ed7891f7 else 0) else (if j = 132 then 0x8000194dca78e0a84de3895207369a90213 else 0))) else (if j < 256 then (if j < 174 then (if j = 156 then 0x800017c647702008e9ce6d1a9646a789a45 else 0) else (if j = 174 then 0x800018564270199a39c39ad8f6924383212 else 0)) else (if j < 278 then (if j = 256 then 0x8000172a1979a226e65b855a156ea96b29b else 0) else (if j = 278 then 0x80001771f956283955fc8757267aac8f1eb else 0)))) else (if j < 387 then (if j < 349 then (if j < 335 then (if j = 280 then 0x80001889a9a061d8757b8d93688e7189dd9 else 0) else (if j = 335 then 0x800016d22580a427361573d9361ac882248 else 0)) else (if j < 355 then (if j = 349 then 0x8000191e12615ff6c2738bdbb59a876728d else 0) else (if j = 355 then 0x800017364e4ca3d99a0f632176d25491212 else 0))) else (if j < 400 then (if j < 392 then (if j = 387 then 0x8000148dfe74ea27fe6b6f9c961eb185a2b else 0) else (if j = 392 then 0x803a4ffd59461dc5fe35f759e59e02499f7 else 0)) else (if j < 402 then (if j = 400 then 0x80001542189f2348ddb1935ed6da3073e10 else 0) else (if j < 406 then (if j = 402 then 0x800013e1e09dd63a52b963d489465a91e38 else 0) else (if j = 406 then 0x803ff85a24a00f0cc127632eb675fc512ac else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 360 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 360 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 360 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 360 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 360 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 360 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 360 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 360 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 360 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 360 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 360 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 360 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 360 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 360 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 360 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 360 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 360 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 360 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 360 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 360 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 360 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 360 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 360 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 360 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 360 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 360 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 360. -/
theorem checked : Rows 360 361 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row360

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
