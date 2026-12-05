import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row400

private def orth (j : Nat) : Nat := (if j = 382 then 0x63a6b358ea65f88b465000605b1b3cd40a8 else 0)
private def unbiased (j : Nat) : Nat := (if j < 338 then (if j < 174 then (if j < 66 then (if j < 15 then (if j < 8 then (if j = 1 then 0x803ffe8a2b806d4330929b91e2f7ed9ad5f else 0) else (if j = 8 then 0x800017aa5272e137c1f5386399325bab591 else 0)) else (if j < 17 then (if j = 15 then 0x8000189d9b7aded8da30629ea6ead7ab54e else 0) else (if j < 36 then (if j = 17 then 0x803ff67945cd57f3e37212590dadb595eb1 else 0) else (if j = 36 then 0x803ff857672d8cfb961916b2f89630f205b else 0)))) else (if j < 106 then (if j < 102 then (if j = 66 then 0x803ff5aba256106b85b52333173e11fdc6d else 0) else (if j = 102 then 0x803fff28ef516d35c9be9e1e954fed75889 else 0)) else (if j < 138 then (if j = 106 then 0x8000181622839eb7fde23da2c9224cab59d else 0) else (if j < 167 then (if j = 138 then 0x80001889996a9f29aa40625d5692cdb3963 else 0) else (if j = 167 then 0x803ffd7cb738f4e6c608b5219667966c035 else 0))))) else (if j < 226 then (if j < 187 then (if j < 186 then (if j = 174 then 0x800018b2787f59f855aa58a417aeeaa0107 else 0) else (if j = 186 then 0x803ff80e25c90a527f70058fbdc618a56d0 else 0)) else (if j < 202 then (if j = 187 then 0x803ff6e76c478e9cb1a81476476218f9078 else 0) else (if j < 214 then (if j = 202 then 0x803ffdb1685fb5c4513eb6d8846b9b84cd4 else 0) else (if j = 214 then 0x803ff6434b54d5ac5165243546fdf5ed0b4 else 0)))) else (if j < 276 then (if j < 233 then (if j = 226 then 0x803f0dcc5e2bae988e76a866575bad5d801 else 0) else (if j = 233 then 0x803ff278acbda209075e46228ded3264a82 else 0)) else (if j < 299 then (if j = 276 then 0x803ff5773964d4ed653127775609e3ec8d7 else 0) else (if j < 330 then (if j = 299 then 0x803ffa373720f54678c7157feb91ec830d1 else 0) else (if j = 330 then 0x803fab1d6b525c0f1cfe45190649dbffdf0 else 0)))))) else (if j < 366 then (if j < 349 then (if j < 343 then (if j < 341 then (if j = 338 then 0x803ff8474a2e4cec95f912b6184a27eb46f else 0) else (if j = 341 then 0x8000192645665f17e9ee62e566e1e6b999b else 0)) else (if j < 344 then (if j = 343 then 0x8000199188701c39962d619bd6caebb494e else 0) else (if j < 346 then (if j = 344 then 0x803d1302c72f5818efff6be005edab74b5a else 0) else (if j = 346 then 0x8000199d607c5b689e6b73da66b2da9c195 else 0)))) else (if j < 354 then (if j < 353 then (if j = 349 then 0x8000191a80599a17da3d61676609e3bd5ac else 0) else (if j = 353 then 0x803e95febb43f947d12f3f5b0a03ff71d0e else 0)) else (if j < 360 then (if j = 354 then 0x803d749e4f387e6769e9319c9a6bff75104 else 0) else (if j < 362 then (if j = 360 then 0x80001935ed6da3073e10542189f2348ddb1 else 0) else (if j = 362 then 0x800019056f5c25791e428a5a05ae9d975d2 else 0))))) else (if j < 394 then (if j < 376 then (if j < 371 then (if j = 366 then 0x803caba905ea1fb3a1864021cffdd781509 else 0) else (if j = 371 then 0x803ffb13702a6a02e9c927b75b85dd72567 else 0)) else (if j < 378 then (if j = 376 then 0x8000142a9a9c29da34c22cab79c281b6ccb else 0) else (if j < 380 then (if j = 378 then 0x8000198e3577df861e0c662359d9e9821cb else 0) else (if j = 380 then 0x8000195e8587dde71d5f73246806d17e523 else 0)))) else (if j < 399 then (if j < 397 then (if j = 394 then 0x803e1485dc79fe83027547989497ffad580 else 0) else (if j < 398 then (if j = 397 then 0x800014a1398e287a4e4d4a53dab63a92e69 else 0) else (if j = 398 then 0x80303b7dd95e518ffcb7379517be82d99fa else 0))) else (if j < 404 then (if j = 399 then 0x80001566789225c8258331ea28be6ebf8fd else 0) else (if j < 407 then (if j = 404 then 0x80366899b2bb801c46272fde9b3a43b9163 else 0) else (if j = 407 then 0x800014bad7ca6459ec125e9f85ee1a8b6cb else 0)))))))

private theorem window0 : allNat 16 (fun d => checkPair 400 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 400 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 400 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 400 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 400 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 400 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 400 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 400 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 400 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 400 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 400 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 400 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 400 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 400 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 400 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 400 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 400 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 400 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 400 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 400 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 400 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 400 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 400 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 400 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 400 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 400 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 400. -/
theorem checked : Rows 400 401 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row400

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
