import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row109
private def orth (j : Nat) : Nat := (if j < 261 then (if j < 197 then (if j < 158 then (if j < 118 then (if j = 111 then 0x6982b68c01dc194d3e0837910f88bcf51a0 else 0) else (if j < 145 then (if j = 118 then 0x7f3ff573e43ab9f3f53b353c549bca5b90a else 0) else (if j = 145 then 0x883f54f3e247bef2d12130fff323d95e924 else 0))) else (if j < 184 then (if j = 158 then 0xf03adefc825c1b1e011df214f54d05ffc92 else 0) else (if j < 193 then (if j = 184 then 0xe3f3c3d7ff3c911e1d8354bca38936ee114 else 0) else (if j = 193 then 0x8abff517d22b94357b9a43f542593c94b79 else 0)))) else (if j < 222 then (if j < 203 then (if j = 197 then 0xde72946bff55cc0cd99a67b7229d67f0521 else 0) else (if j < 211 then (if j = 203 then 0x8f01965835ea542db5de4b95ee70bdffd1c else 0) else (if j = 211 then 0xd63704fbff38126e1937403dc4011deb15b else 0))) else (if j < 225 then (if j = 222 then 0xd430749fff528f2c518a5f70f46156fdd0f else 0) else (if j < 259 then (if j = 225 then 0x77bfd623c8307b64691f1ffff4c78a54176 else 0) else (if j = 259 then 0xeb78ade4755e9d7e7d24ffd383395af3cd1 else 0))))) else (if j < 312 then (if j < 275 then (if j < 263 then (if j = 261 then 0x8fbff3dbd0771174672e4f7d440549407a5 else 0) else (if j < 270 then (if j = 263 then 0x89bff3dbf84f0d856ba44d378139797ff8f else 0) else (if j = 270 then 0x873ff347ce4e3c6439552b39a3dfae7ed19 else 0))) else (if j < 291 then (if j = 275 then 0xec305eac4d6c57ad9d77e357f4b53effc8a else 0) else (if j < 304 then (if j = 291 then 0x7c3ff57bdc515133e7763a78146d265c3e5 else 0) else (if j = 304 then 0x823ce683b5353a43c1432efff4a38455d43 else 0)))) else (if j < 374 then (if j < 330 then (if j = 312 then 0x937f53a3cf748eb44f79493ff279814c78c else 0) else (if j < 364 then (if j = 330 then 0xd573450bff4f8e4ce9634c7494996efa50a else 0) else (if j = 364 then 0xd4f36477ff48928d61425576f3d918f8d4a else 0))) else (if j < 395 then (if j < 381 then (if j = 374 then 0xe8af3e70505cda6e2d71ffd513e15ce94b7 else 0) else (if j = 381 then 0x8bfff487e64f8f2467b03abc81fd6775394 else 0)) else (if j < 403 then (if j = 395 then 0xfff1cf94546493bed944f45fe404e8f4079 else 0) else (if j = 403 then 0xde35f4cfc5530dcf610947fff2ed52e194f else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 405 then (if j = 381 then 0x80001a7606951e26d5717763093a476adb4 else 0) else (if j < 407 then (if j = 405 then 0x803ff3f582a56533cba6bb23644db6a5181 else 0) else (if j = 407 then 0x8035286dbfce625b18016a2925f5f46d6a0 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 109 orth unbiased (109 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 11 (fun d => checkPair 109 orth unbiased (109 + (288 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 109 pass both released edge tests. -/
theorem checked : Rows 109 110 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window160
  · exact window176
  · exact window192
  · exact window208
  · exact window224
  · exact window240
  · exact window256
  · exact window272
  · exact window288
end Row109

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
