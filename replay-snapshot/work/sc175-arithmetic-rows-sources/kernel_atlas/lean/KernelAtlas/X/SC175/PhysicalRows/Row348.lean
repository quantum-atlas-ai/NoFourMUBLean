import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row348

private def orth (j : Nat) : Nat := (if j < 178 then (if j < 62 then (if j < 46 then (if j = 7 then 0xc9b1dbd95852bff4754cff5254bf0e58140 else 0) else (if j < 57 then (if j = 46 then 0xc2779cd514587ff41d50fa14d32b605b932 else 0) else (if j = 57 then 0x753ff468ea5e3e1367c86dd5914fce437c2 else 0))) else (if j < 72 then (if j = 62 then 0x79ff945d085ebff397836650b2bf984bfe6 else 0) else (if j < 141 then (if j = 72 then 0x8dfff45bce403d94d90d6c3b032bed29545 else 0) else (if j = 141 then 0xd67abf651248fea36d2dee5242cfff4d93b else 0)))) else (if j < 261 then (if j < 193 then (if j = 178 then 0xd4b70de92f4f7ff3d526fd11e3f7ae43935 else 0) else (if j < 236 then (if j = 193 then 0x793ff3e52883fb52f35e50d3e313d755390 else 0) else (if j = 236 then 0xe0b47e355340bff3c12ff6cea477ad48d4e else 0))) else (if j < 271 then (if j < 267 then (if j = 261 then 0x85bff4a92d437dd423b67dd1c213b441baf else 0) else (if j = 267 then 0xbf34eba54c56bff43565f61494cb055d931 else 0)) else (if j < 291 then (if j = 271 then 0x823ff367a74d3ed539115b7f331bcd4090b else 0) else (if j = 291 then 0x7dbff2e50e75fc8467814d5333d7c8423d4 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 310 then (if j < 125 then (if j < 80 then (if j < 30 then (if j < 29 then (if j = 4 then 0x8000163a3d63a43896406163f322c297257 else 0) else (if j = 29 then 0x803ff50e308728d7d5ef91d7201b37b6e2f else 0)) else (if j < 45 then (if j = 30 then 0x803ff5b983842c587a1c99deb4dad385191 else 0) else (if j < 60 then (if j = 45 then 0x800017cdaf7baca6f9e85bdf655eec7aa6f else 0) else (if j = 60 then 0x803ff73d7d61a9d64aff8c1cc616ef89d69 else 0)))) else (if j < 96 then (if j < 93 then (if j = 80 then 0x800016ba366ca5a8a9e461247356cb97a36 else 0) else (if j = 93 then 0x80001a117a5a22181e72729e23df0282653 else 0)) else (if j < 100 then (if j = 96 then 0x803ff6394e5f2f9832a39f9e651ed387964 else 0) else (if j < 111 then (if j = 100 then 0x80001775e676ab8815a75b6433971291614 else 0) else (if j = 111 then 0x800016cdef80abd8cd6c5be5e34314959f9 else 0))))) else (if j < 224 then (if j < 168 then (if j < 157 then (if j = 125 then 0x803ff754d277afc6dac9929ea53ec99595f else 0) else (if j = 157 then 0x803ffbece2a570f10e3c82e1d08f9e98db3 else 0)) else (if j < 172 then (if j = 168 then 0x803ffa94e69c2c1226bb8b1f8123a28c1c2 else 0) else (if j < 203 then (if j = 172 then 0x800016c26380a6e4ce4b53a5359ad270666 else 0) else (if j = 203 then 0x800015ea0f7668992dcb5c65738eeb98609 else 0)))) else (if j < 254 then (if j < 225 then (if j = 224 then 0x803ffa50eab928331e548cddb193bf83dc1 else 0) else (if j = 225 then 0x803f3a99e3ae001df9401fdcb61725b7a2d else 0)) else (if j < 280 then (if j = 254 then 0x803ff54a0b62a777faa49a1be62ee378d89 else 0) else (if j < 292 then (if j = 280 then 0x803ff6463f87ef6721539cd4728ebda8e43 else 0) else (if j = 292 then 0x800015f24e8ae34616515ea415deb46da64 else 0)))))) else (if j < 365 then (if j < 331 then (if j < 317 then (if j < 316 then (if j = 310 then 0x8000195d936d27a7860783e09402e2841f6 else 0) else (if j = 316 then 0x80001b46a496a802a108836808330841959 else 0)) else (if j < 322 then (if j = 317 then 0x803d177bff940f0800e267fe34422f71d79 else 0) else (if j < 324 then (if j = 322 then 0x800016260287a866a6285ea106b2af6be6b else 0) else (if j = 324 then 0x80001b61aa5a63f6ca2377ddc37acc99e33 else 0)))) else (if j < 349 then (if j < 341 then (if j = 331 then 0x803ff4b1789fbf569d414cae210bef8fd7d else 0) else (if j = 341 then 0x803ffb4d9b63d6dc5d7f63a6c53b5f44647 else 0)) else (if j < 361 then (if j = 349 then 0x803ffc061065d079b1e566e3a5237e57a07 else 0) else (if j < 364 then (if j = 361 then 0x803ff5edd64d2af72f01a19c28de6076d45 else 0) else (if j = 364 then 0x803ff9365267292b28698f5bc12f6688635 else 0))))) else (if j < 393 then (if j < 370 then (if j < 369 then (if j = 365 then 0x803f0571a83ca1aefe31649dc31619ffdb5 else 0) else (if j = 369 then 0x803ffb59ee9513257a5758a1820f5687e8f else 0)) else (if j < 382 then (if j = 370 then 0x803ff5e16a4e3b4b655a48171843ec1fef4 else 0) else (if j < 392 then (if j = 382 then 0x800019ce1e80ea754d73902528865261976 else 0) else (if j = 392 then 0x80001ac2208e18842a65a16865b5cb5da47 else 0)))) else (if j < 397 then (if j < 396 then (if j = 393 then 0x800ac83955657ff545b843e4859f009e1ca else 0) else (if j = 396 then 0x803ffb0a07ca8db6c1825fe1c2971d7d2ae else 0)) else (if j < 399 then (if j = 397 then 0x800015fe74b3956bd8f38e1e8293318ddd3 else 0) else (if j < 401 then (if j = 399 then 0x803f386d446512f7e3e65bd6a47e5c6b7ff else 0) else (if j = 401 then 0x800018ad656d5a595ac08ae2e5cdd471e99 else 0)))))))

private theorem window0 : allNat 16 (fun d => checkPair 348 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 348 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 348 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 348 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 348 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 348 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 348 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 348 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 348 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 348 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 348 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 348 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 348 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 348 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 348 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 348 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 348 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 348 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 348 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 348 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 348 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 348 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 348 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 348 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 348 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 348 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 348. -/
theorem checked : Rows 348 349 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row348

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
