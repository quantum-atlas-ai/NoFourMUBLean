import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row251

private def orth (j : Nat) : Nat := (if j < 180 then (if j < 104 then (if j < 45 then (if j < 12 then (if j = 6 then 0x823ff4f1833c3ff3178e269246f7884bbd0 else 0) else (if j < 22 then (if j = 12 then 0x7efc65d5523a7ff377752516b66f74437e4 else 0) else (if j = 22 then 0x99c01f7569da539574bbed482ee1225499d else 0))) else (if j < 71 then (if j = 45 then 0xe639f5c604e6118dfc5c48516ffcf0ee122 else 0) else (if j < 83 then (if j = 71 then 0xd27585da6ed5108d3c7155132ffd24e00d7 else 0) else (if j = 83 then 0xd67cd3fd8be84d1417ff5e8e0fa52b32bc9 else 0)))) else (if j < 151 then (if j < 118 then (if j = 104 then 0x807ff57b502f10583f83437af3358b4ebb2 else 0) else (if j < 145 then (if j = 118 then 0x797d147d8233bff4577e32d2173f893cbca else 0) else (if j = 145 then 0x7bbff4f58a2d7dc41ba2450c263fc744bc1 else 0))) else (if j < 157 then (if j = 151 then 0x7dfff45b484bd196f39e5276561d8132382 else 0) else (if j < 168 then (if j = 157 then 0xe3bae43162f64e6353ff3e4d7fdd15517e0 else 0) else (if j = 168 then 0xd53834756ef14da46bbd470efe7d5041fff else 0))))) else (if j < 270 then (if j < 225 then (if j < 182 then (if j = 180 then 0xc17e1375c3e3881567f86fcabffd6a2778f else 0) else (if j < 224 then (if j = 182 then 0xc4b933dda8eecce5378c5bce1d618335fff else 0) else (if j = 224 then 0xc8ba64618be44a0537e14f8beffd674438d else 0))) else (if j < 259 then (if j = 225 then 0x7d3ce3099b4b7ff48755249539374544b78 else 0) else (if j < 268 then (if j = 259 then 0xab024ffd77e20df574c6eec6bd95164d62a else 0) else (if j = 268 then 0x817ff3cef23d5429db6e5af3d26da149ff5 else 0)))) else (if j < 288 then (if j < 271 then (if j = 270 then 0x80bd561d7e317d53e3693d12f51f8d42fff else 0) else (if j < 275 then (if j = 271 then 0x88bff5cf2a2a1257cfa4487d934d3160381 else 0) else (if j = 275 then 0x8fc01e31a3d38fd688e4e10b8d555d445ff else 0))) else (if j < 304 then (if j < 292 then (if j = 288 then 0xd97725ae7ad7950d5c164859cffcf0f1c8d else 0) else (if j = 292 then 0xbff9658ec2c60d8c74cf6e926ffd4cd4084 else 0)) else (if j < 373 then (if j = 304 then 0x813fc2d9b43c3ff457932d0d496f754738c else 0) else (if j = 373 then 0xc47ff35d9bf04b94cfe162891f857234fbf else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 359 then (if j < 304 then (if j < 180 then (if j < 145 then (if j = 83 then 0x800018cd95722b89316c9414164ad88bdd6 else 0) else (if j = 145 then 0x80001696419f21972dbb969667e250879da else 0)) else (if j < 297 then (if j = 180 then 0x8000171dfe7925aa017d8996c64aa7931ea else 0) else (if j = 297 then 0x800017b5f5a327d63d869ad339de7877196 else 0))) else (if j < 349 then (if j < 322 then (if j = 304 then 0x800019766a6a99099d98a79986963c7edee else 0) else (if j = 322 then 0x8000172dd874e4d6fa7f939875ceb16367a else 0)) else (if j < 355 then (if j = 349 then 0x803ff64e7b9b953a499f8160b57a97512b6 else 0) else (if j = 355 then 0x803ffba65073d29b5cf86e06178b2c75f01 else 0)))) else (if j < 386 then (if j < 379 then (if j < 368 then (if j = 359 then 0x80001b19287328fa91139a4f3712ae949e0 else 0) else (if j = 368 then 0x800016b9867bdeba6259969cb79e1f7e1dd else 0)) else (if j < 385 then (if j = 379 then 0x803ff6ba5811968b477b99cf1552ec36790 else 0) else (if j = 385 then 0x80001586a5b687a65711952528fd7257a4b else 0))) else (if j < 395 then (if j < 392 then (if j = 386 then 0x803ff4f143c7e32cd4fb79e8460e384baab else 0) else (if j = 392 then 0x80001c358b7c5f933ab0742848821e7818e else 0)) else (if j < 405 then (if j = 395 then 0x80001631b772e688726f775b8686a384a16 else 0) else (if j = 405 then 0x803ff57dce7a64f4777eb61a1a89ab51df3 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 251 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 251 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 251 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 251 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 251 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 251 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 251 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 251 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 251 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 251 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 251 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 251 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 251 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 251 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 251 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 251 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 251 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 251 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 251 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 251 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 251 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 251 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 251 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 251 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 251 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 251 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 251. -/
theorem checked : Rows 251 252 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row251

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
