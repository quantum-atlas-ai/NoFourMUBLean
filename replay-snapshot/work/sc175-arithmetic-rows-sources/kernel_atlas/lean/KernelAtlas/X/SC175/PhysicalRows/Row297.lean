import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row297

private def orth (j : Nat) : Nat := (if j < 128 then (if j < 78 then (if j < 59 then (if j < 31 then (if j = 0 then 0x783ff44fad5c10b4d3914af743d9575a7ab else 0) else (if j = 31 then 0xcdba645fff408d6df19659b913cd4df68ef else 0)) else (if j < 75 then (if j = 59 then 0x8c7ff5f39d277fe49d250fbeb5676f5ada3 else 0) else (if j = 75 then 0x8a7ed7b3832d7ca3813131bff4ff973c972 else 0))) else (if j < 117 then (if j < 99 then (if j = 78 then 0xd339f51bff400dae155c3f3ac46155fa502 else 0) else (if j = 99 then 0xd8b9f57bb333d08efd5941fff45543d8941 else 0)) else (if j < 124 then (if j = 117 then 0x863ff687ba2d79d45d3d3539b5d3aa5152e else 0) else (if j = 124 then 0x7b7ff5d3a940bed2ed39373ea3f7c64fd38 else 0)))) else (if j < 200 then (if j < 144 then (if j < 136 then (if j = 128 then 0x827ff5b3a7379284abbd3336143d4d707b6 else 0) else (if j = 136 then 0xcc77758fff44506c85674b72f4f140fd933 else 0)) else (if j < 147 then (if j = 144 then 0xe73695e3ff2d11ee89152f7db4d113f2d56 else 0) else (if j = 147 then 0x77bff463a5628e3403d63dfd2341854efa7 else 0))) else (if j < 230 then (if j < 208 then (if j = 200 then 0x78fff4cfb63ffc644d402db784f7c26952e else 0) else (if j = 208 then 0xd932e57fff35d56c89533ff1f6491bfdd3d else 0)) else (if j < 247 then (if j = 230 then 0xef7056804cffcffded9a3ad91f08e8f4d07 else 0) else (if j < 290 then (if j = 247 then 0x873f7627b32f7fd389281bbff47fa46054f else 0) else (if j = 290 then 0xdcb386c063eacf0cee174212be3910ffd2f else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 287 then (if j < 150 then (if j < 117 then (if j < 59 then (if j = 0 then 0x800017fdba89a2b8f5b9695efa9a6b6a5b1 else 0) else (if j = 59 then 0x80001a25a7999238fe06839bf9d1fe6ce0f else 0)) else (if j < 128 then (if j = 117 then 0x800018017a845d29225b6ade3a25f371232 else 0) else (if j < 149 then (if j = 128 then 0x80001969b478e42799e76de09a5a7b615aa else 0) else (if j = 149 then 0x800019a6877122a5d1ad726857daa7465fd else 0)))) else (if j < 210 then (if j < 173 then (if j = 150 then 0x8000174e8a881ea769c047e8ba26614a643 else 0) else (if j < 200 then (if j = 173 then 0x803ff99a766a611825616c25790a0a6c1fd else 0) else (if j = 200 then 0x800017dd599b9eb79a716ca02a3de764644 else 0))) else (if j < 251 then (if j = 210 then 0x80001881fd52a7d62a926822383e7951272 else 0) else (if j < 258 then (if j = 251 then 0x800019ad339de78771967b5f5a327d63d86 else 0) else (if j = 258 then 0x800019d56fa3d4f7da498f1c295dcc6d22b else 0))))) else (if j < 346 then (if j < 302 then (if j < 290 then (if j = 287 then 0x800016ea73779db7a2324ae729e2754ce43 else 0) else (if j = 290 then 0x8000179abd721bf86dba6ba878429048a09 else 0)) else (if j < 327 then (if j = 302 then 0x800018d9d9a61fd87d3d629f9b82645d9c4 else 0) else (if j < 336 then (if j = 327 then 0x803ff9d624632a43ca4436dfebf2209fd8c else 0) else (if j = 336 then 0x800016129e6fe24756264d68797e7a4aa40 else 0)))) else (if j < 378 then (if j < 362 then (if j = 346 then 0x803ff926de8edaa5599e7d228745d28de0b else 0) else (if j < 365 then (if j = 362 then 0x803ff587044c34166590979f57d5739e1ce else 0) else (if j = 365 then 0x803ff72a5d36e4f5d33b46221c7df19216f else 0))) else (if j < 397 then (if j = 378 then 0x803ff9316da89cc9917459f056a1ef6067d else 0) else (if j < 405 then (if j = 397 then 0x803ff6e9b45b3f68491e5d159847c97c567 else 0) else (if j = 405 then 0x803e37c516ffd045629e4522ef1a294b5a3 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 297 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 297 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 297 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 297 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 297 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 297 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 297 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 297 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 297 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 297 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 297 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 297 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 297 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 297 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 297 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 297 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 297 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 297 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 297 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 297 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 297 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 297 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 297 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 297 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 297 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 297 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 297. -/
theorem checked : Rows 297 298 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row297

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
