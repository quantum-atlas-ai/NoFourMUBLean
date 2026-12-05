import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row278

private def orth (j : Nat) : Nat := (if j < 148 then (if j < 89 then (if j < 37 then (if j < 15 then (if j < 10 then (if j = 8 then 0x22f7d3c97fdd92b3bfff53527e89263e3cb else 0) else (if j = 10 then 0x88bff423bc41cea5dfd3457ec4f9423bf90 else 0)) else (if j < 34 then (if j = 15 then 0x8f7cffd16e55685cc7de30a1fd8ca575b6 else 0) else (if j = 34 then 0x7abff58ba45fd671e79b4d3699cd2832aff else 0))) else (if j < 61 then (if j < 51 then (if j = 37 then 0x893ff53b945151b46ba347bb2671563ff40 else 0) else (if j = 51 then 0xbc4737d22e267b2e48013290258f59e7dd8 else 0)) else (if j < 74 then (if j = 61 then 0x87fff4894a46fbb40fbb33519657bb54779 else 0) else (if j < 81 then (if j = 74 then 0x5c4136e9abd2522f585a4e8ffffccfde97e else 0) else (if j = 81 then 0x76c016cdb1da943f581835d46eecdef5975 else 0))))) else (if j < 121 then (if j < 108 then (if j < 106 then (if j = 89 then 0x3334a5056fc6d2d44ff54b520ffd3f58f12 else 0) else (if j = 106 then 0x2cf4e4b969cd4f250fff5a939ff1353f330 else 0)) else (if j < 112 then (if j = 108 then 0x923f1540ef51ff730bc1005a67036e55bd4 else 0) else (if j = 112 then 0xbac99905470077ffe10039d2941385dcdf4 else 0))) else (if j < 137 then (if j < 133 then (if j = 121 then 0x843ff483bf554e4517a445f83671a428786 else 0) else (if j = 133 then 0x63c016b1bec3123e68cc5ad0eddd10de587 else 0)) else (if j < 143 then (if j = 137 then 0x7140e68225d04d6e508f50515ffd12e2112 else 0) else (if j < 146 then (if j = 143 then 0x83fff4b52f427ed3a3c61c53e6dba54b3c9 else 0) else (if j = 146 then 0x87fff71d3d3cf9d2f3b03f52d343bd52ffe else 0)))))) else (if j < 300 then (if j < 219 then (if j < 173 then (if j < 153 then (if j = 148 then 0x8d80170214ce122d587c37d84f4515e9911 else 0) else (if j = 153 then 0x313ae56526dcd163e7ff3154ce3d4c47ff5 else 0)) else (if j < 198 then (if j = 173 then 0x16ba8e492de3dd55d069ffcedf25563ad09 else 0) else (if j = 198 then 0x3f38a5b126c7d7337bff3d965f950c62b2a else 0))) else (if j < 246 then (if j < 241 then (if j = 219 then 0x953f77910a47fb52af922519f3879755fff else 0) else (if j = 241 then 0x907ff595264e7cb2afc61695b62f995efab else 0)) else (if j < 255 then (if j = 246 then 0x8b7de6a50937bd541f94371793c3b4423ff else 0) else (if j < 285 then (if j = 255 then 0x84fff5f9102cfe0423d84490e4fbf2403b1 else 0) else (if j = 285 then 0x793ff3877e5191962fb75838f51d5a36f96 else 0))))) else (if j < 346 then (if j < 334 then (if j < 320 then (if j = 300 then 0x79bff41fd75c8f33abd4493699797115350 else 0) else (if j = 320 then 0x78ff444ba243d14627a043f7c4757f367ff else 0)) else (if j < 343 then (if j = 334 then 0x2475a3f5a6cc10f47fff5e8f6f994f47b3e else 0) else (if j = 343 then 0x337ffad87e194c6442bffc7ff31394057c else 0))) else (if j < 360 then (if j < 347 then (if j = 346 then 0x2173ce556fd25de5e05bea4c9ffd59538e8 else 0) else (if j = 347 then 0x23b7e43d7dd95123fbff46cf8ea5634a7b7 else 0)) else (if j < 378 then (if j = 360 then 0x36b9d51916d65563dbff44578ea906467ad else 0) else (if j < 399 then (if j = 378 then 0x3639d53d52ccd413b3ff38d28fa53961f4d else 0) else (if j = 399 then 0x82fff4f7c749d0d42fbd3c79e7654f2fb8b else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 376 then (if j < 360 then (if j = 327 then 0x803ffc369e9cae23d00c50b270270e75ea9 else 0) else (if j = 360 then 0x800018757267aac8f1eb771f956283955fc else 0)) else (if j < 378 then (if j = 376 then 0x80001909508a268bc4ed799a75d653a760d else 0) else (if j = 378 then 0x80001a7e5c7621c7114d8522853a5588202 else 0))) else (if j < 402 then (if j < 399 then (if j = 391 then 0x800016a1b049f6972e4e53d638a66f9725a else 0) else (if j = 399 then 0x80001a41c662631809ed78dcb5ae509ea1e else 0)) else (if j < 406 then (if j = 402 then 0x800014aad6a2820a1ecf8ba5d8799b67220 else 0) else (if j = 406 then 0x803a7ee9c48b867a1967ffdd83c9f247229 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 278 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 278 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 278 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 278 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 278 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 278 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 278 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 278 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 278 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 278 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 278 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 278 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 278 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 278 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 278 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 278 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 278 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 278 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 278 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 278 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 278 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 278 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 278 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 278 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 278 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 278 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 278. -/
theorem checked : Rows 278 279 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row278

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
