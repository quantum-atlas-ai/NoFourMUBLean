import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row251
private def orth (j : Nat) : Nat := (if j < 275 then (if j < 270 then (if j < 268 then (if j = 259 then 0xab024ffd77e20df574c6eec6bd95164d62a else 0) else (if j = 268 then 0x817ff3cef23d5429db6e5af3d26da149ff5 else 0)) else (if j < 271 then (if j = 270 then 0x80bd561d7e317d53e3693d12f51f8d42fff else 0) else (if j = 271 then 0x88bff5cf2a2a1257cfa4487d934d3160381 else 0))) else (if j < 292 then (if j < 288 then (if j = 275 then 0x8fc01e31a3d38fd688e4e10b8d555d445ff else 0) else (if j = 288 then 0xd97725ae7ad7950d5c164859cffcf0f1c8d else 0)) else (if j < 304 then (if j = 292 then 0xbff9658ec2c60d8c74cf6e926ffd4cd4084 else 0) else (if j < 373 then (if j = 304 then 0x813fc2d9b43c3ff457932d0d496f754738c else 0) else (if j = 373 then 0xc47ff35d9bf04b94cfe162891f857234fbf else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 368 then (if j < 349 then (if j < 304 then (if j = 297 then 0x800017b5f5a327d63d869ad339de7877196 else 0) else (if j < 322 then (if j = 304 then 0x800019766a6a99099d98a79986963c7edee else 0) else (if j = 322 then 0x8000172dd874e4d6fa7f939875ceb16367a else 0))) else (if j < 355 then (if j = 349 then 0x803ff64e7b9b953a499f8160b57a97512b6 else 0) else (if j < 359 then (if j = 355 then 0x803ffba65073d29b5cf86e06178b2c75f01 else 0) else (if j = 359 then 0x80001b19287328fa91139a4f3712ae949e0 else 0)))) else (if j < 386 then (if j < 379 then (if j = 368 then 0x800016b9867bdeba6259969cb79e1f7e1dd else 0) else (if j < 385 then (if j = 379 then 0x803ff6ba5811968b477b99cf1552ec36790 else 0) else (if j = 385 then 0x80001586a5b687a65711952528fd7257a4b else 0))) else (if j < 395 then (if j < 392 then (if j = 386 then 0x803ff4f143c7e32cd4fb79e8460e384baab else 0) else (if j = 392 then 0x80001c358b7c5f933ab0742848821e7818e else 0)) else (if j < 405 then (if j = 395 then 0x80001631b772e688726f775b8686a384a16 else 0) else (if j = 405 then 0x803ff57dce7a64f4777eb61a1a89ab51df3 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 13 (fun d => checkPair 251 orth unbiased (251 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 251 pass both released edge tests. -/
theorem checked : Rows 251 252 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row251

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
