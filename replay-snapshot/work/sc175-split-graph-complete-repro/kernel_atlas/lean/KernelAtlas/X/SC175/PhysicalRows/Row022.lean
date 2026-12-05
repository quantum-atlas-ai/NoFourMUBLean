import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row022

private def orth (j : Nat) : Nat := (if j < 169 then (if j < 99 then (if j < 31 then (if j < 16 then (if j < 14 then (if j = 0 then 0x8d401e60f7f79485f0d0d2944d7a1c51cb0 else 0) else (if j = 14 then 0x904013f17852f6941bd378d683578840b56 else 0)) else (if j < 25 then (if j = 16 then 0xaf73ffd5147503f3cc2f2c7d50593ed131 else 0) else (if j = 25 then 0x9601af8d2049377594fdd8545473ff3855f else 0))) else (if j < 58 then (if j < 43 then (if j = 31 then 0xec7e4267fc457d35253a763ff35f8a2b51b else 0) else (if j = 43 then 0x725fe5e24cd21dfc52fe0b4544e5e1997 else 0)) else (if j < 78 then (if j = 58 then 0x9400123d7a4978952bff6fd0f497a82bbb7 else 0) else (if j < 84 then (if j = 78 then 0xf0b9d2e7a741b9f78919483ff4378143146 else 0) else (if j = 84 then 0x64823ebcd6fe0e453551ffd0fdd56e528c4 else 0))))) else (if j < 144 then (if j < 128 then (if j < 109 then (if j = 99 then 0xf27331039a4f7908115631fe7343ff5d50e else 0) else (if j = 109 then 0x476affd9e37d57f1c66ec4366bd4ee019b else 0)) else (if j < 136 then (if j = 128 then 0x7bc06edcb5ffd4453504eed4ac81fa6105d else 0) else (if j = 136 then 0xf97c22f7ff353af6d10d543bf393f01f9a0 else 0))) else (if j < 150 then (if j < 147 then (if j = 144 then 0xfc2f625fc63738892cf529bd73e7ff40189 else 0) else (if j = 147 then 0x9e028ddd21ffd7b6485cc592bc62c458084 else 0)) else (if j < 162 then (if j = 150 then 0x75401ec14c46bbe630a0f9cfa54f7834582 else 0) else (if j < 163 then (if j = 162 then 0xf235319bf147bb46e51f4f7e42abff3d940 else 0) else (if j = 163 then 0x7e801e850c5479b52d1cee55646f7a48d39 else 0)))))) else (if j < 289 then (if j < 229 then (if j < 204 then (if j < 190 then (if j = 169 then 0x8bc2743d753c3544e7ff9219331f623432c else 0) else (if j = 190 then 0x871cef9bf41cf7ef4caffcad674fbe3130 else 0)) else (if j < 208 then (if j = 204 then 0x88c013899c487545a3a67a1155234a39b8a else 0) else (if j = 208 then 0xfdb3540faa1aba58c51440f68577ff1f5bd else 0))) else (if j < 245 then (if j < 235 then (if j = 229 then 0x72801ee4f6f5ce654942e6512f416244d0f else 0) else (if j = 235 then 0xae01a299366bb8b3d3f750d553bbff337ae else 0)) else (if j < 251 then (if j = 245 then 0x78401f9962403774e507df4e7497df46180 else 0) else (if j < 287 then (if j = 251 then 0x66401ed482ee1225499df7569da539574bb else 0) else (if j = 287 then 0x8b401eb56039b9f59109f391e62b7734d40 else 0))))) else (if j < 333 then (if j < 302 then (if j < 299 then (if j = 289 then 0xf35bfc166514a7eb511ead1d38942ffd14 else 0) else (if j = 299 then 0x3aeaf49e14149ff10e5fb52d51090ffd13 else 0)) else (if j < 325 then (if j = 302 then 0x86401e653fff90f5eca0d40ebe72134bce8 else 0) else (if j = 325 then 0xd7aeffd5f4e525e2cb8e6cbe4855eed174 else 0))) else (if j < 339 then (if j < 336 then (if j = 333 then 0x7182dde92b4cbd35290bffd33517394b522 else 0) else (if j = 336 then 0x8ec01f997b2ef775d4f9ddcf35afe833d75 else 0)) else (if j < 366 then (if j = 339 then 0x81c1aed0f1ffd224ad0fe250ed6e1a5d47e else 0) else (if j < 384 then (if j = 366 then 0xa28013553767f7846bc352d4a49b9c383c9 else 0) else (if j = 384 then 0xad8013c5256e77132ff457db02a7e33cf72 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 366 then (if j < 339 then (if j = 162 then 0x800017d9d7989f1726179118f9bd7c7965d else 0) else (if j = 339 then 0x800017ee8b6d97e7227e7e1ee7f98779aae else 0)) else (if j < 392 then (if j = 366 then 0x80001ae6356618b74a1d9ba0d8e15d889ce else 0) else (if j = 392 then 0x80001bcd427bd69616eda65909915477a41 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 22 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 22 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 22 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 22 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 22 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 22 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 22 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 22 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 22 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 22 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 22 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 22 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 22 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 22 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 22 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 22 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 22 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 22 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 22 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 22 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 22 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 22 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 22 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 22 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 22 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 22 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 22. -/
theorem checked : Rows 22 23 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row022

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
