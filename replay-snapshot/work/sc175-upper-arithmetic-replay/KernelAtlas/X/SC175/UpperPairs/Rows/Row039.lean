import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row039
private def orth (j : Nat) : Nat := (if j < 189 then (if j < 130 then (if j < 96 then (if j < 60 then (if j = 42 then 0x9d00125bc8533565e58764b67283e343975 else 0) else (if j < 79 then (if j = 60 then 0xd8fba1816ca3b433bb752bcfe5a3ee3ffff else 0) else (if j = 79 then 0x7d3ffead12d5d5448576e3957da15e5d4e0 else 0))) else (if j < 125 then (if j < 103 then (if j = 96 then 0xe832f055a576f4c537d25091c4dfff2dfb5 else 0) else (if j = 103 then 0x91fffec5125413afecbafd4305fda3d755c else 0)) else (if j < 126 then (if j = 125 then 0xd7f54191789633a3f3963d14649fff3f3a5 else 0) else (if j = 126 then 0xde775ffd355d367500b1e550b463c945969 else 0)))) else (if j < 139 then (if j < 132 then (if j < 131 then (if j = 130 then 0xc8774ffd3764b373512dd35433f3f455d29 else 0) else (if j = 131 then 0x7c7fff24f0e6d27395a1f5d2fe29475f8ac else 0)) else (if j < 134 then (if j = 132 then 0x7700135b455c73b69d9260b93413545bd24 else 0) else (if j = 134 then 0x85801153a774b414d5be68bab1ff9f5e91b else 0))) else (if j < 181 then (if j < 152 then (if j = 139 then 0x7effff3933ef562410dcd40fee422657c9d else 0) else (if j = 152 then 0x7bffef9d474e0c5ffcd7f34c83e561fcd1e else 0)) else (if j < 183 then (if j = 181 then 0x82bffef4cf56d27fe0faea46c4adf0e8130 else 0) else (if j = 183 then 0xcdb57ffd4b5eb014d507c053b487fd4b179 else 0))))) else (if j < 254 then (if j < 217 then (if j < 196 then (if j < 194 then (if j = 189 then 0x75ffff2d17e197c46105c3156e8df550cc2 else 0) else (if j = 194 then 0x84fd4e5d7e46106fa0e4ffc9963535e291c else 0)) else (if j < 214 then (if j = 196 then 0x71c0113fa66135b6d179443cc2a7e85ad29 else 0) else (if j = 214 then 0x8cfff12e038d85fdff9e760a346172e037c else 0))) else (if j < 240 then (if j < 221 then (if j = 217 then 0xd774bffd4a54f5449ce8df92c4fbdc44929 else 0) else (if j = 221 then 0x8f3ffee58b51129f0c8cfa89555d25e3d76 else 0)) else (if j < 253 then (if j = 240 then 0xd13acffd136538c360f7f7133397ab58102 else 0) else (if j = 253 then 0x7e7fff4517da52143980df93bf4d2c4b51b else 0)))) else (if j < 328 then (if j < 296 then (if j < 256 then (if j = 254 then 0xf8fcd059bb6b79845bd35f0a547ff632bff else 0) else (if j = 256 then 0x873fff3d265093ff78ace544f501bde817f else 0)) else (if j < 313 then (if j = 296 then 0xc8761fcd0269b2b4392cc659c44fff49914 else 0) else (if j = 313 then 0xdd776ff55651f9642cc5ffcee513954a112 else 0))) else (if j < 349 then (if j < 341 then (if j = 328 then 0xd0382fa11763f8d3a4fcffd5e4ef704e8be else 0) else (if j = 341 then 0x84bfff35a44a0dafa4a4fd0db4c0fbf4d33 else 0)) else (if j < 396 then (if j = 349 then 0x87ff9f314d49505ffcbdf9038581bde4136 else 0) else (if j = 396 then 0x86ffff6d2cec5054193de84f7f39894b0e5 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 349 then (if j < 296 then (if j = 56 then 0x800016b1e47aa6ab5d459f6296b174a35ad else 0) else (if j = 296 then 0x80001435c07fe658c69d881bf801439c26e else 0)) else (if j < 405 then (if j = 349 then 0x8000177e917c5a4616768226d7c58680a12 else 0) else (if j < 406 then (if j = 405 then 0x803760059ebfa5d77f279f1c8ae490ba589 else 0) else (if j = 406 then 0x803b29a9cfbb401bdde1826a46deb86255b else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 39 orth unbiased (39 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 1 (fun d => checkPair 39 orth unbiased (39 + (368 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 39 pass both released edge tests. -/
theorem checked : Rows 39 40 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window304
  · exact window320
  · exact window336
  · exact window352
  · exact window368
end Row039

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
