import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row067
private def orth (j : Nat) : Nat := (if j < 236 then (if j < 168 then (if j < 118 then (if j < 71 then (if j = 70 then 0x8ac024b78e3bd25ffd33457e255514ed0ec else 0) else (if j < 83 then (if j = 71 then 0x728014d7ab54cdffa1064efb74311df4912 else 0) else (if j = 83 then 0x908015336659db43ef3845f6b5192173749 else 0))) else (if j < 145 then (if j < 141 then (if j = 118 then 0x12359f451b3993fffcf0e7dcf5bc60f5ced else 0) else (if j = 141 then 0xe8b3467b9e56bb104da65cfff2c3de508bf else 0)) else (if j < 157 then (if j = 145 then 0x12779e314643162ffcc1e019958c82e8163 else 0) else (if j = 157 then 0x7bc0157376309bb3e7b8357414092a9f341 else 0)))) else (if j < 182 then (if j < 178 then (if j < 172 then (if j = 168 then 0x8980154396511732eba83435a4911976bbe else 0) else (if j = 172 then 0x96442597284952afd12f473ff4e146c315b else 0)) else (if j < 180 then (if j = 178 then 0xfb36a7d7cd2bf992356845bff40ff0440e8 else 0) else (if j = 180 then 0xafc0134f857f5743bf4848be0431604db5c else 0))) else (if j < 224 then (if j < 193 then (if j = 182 then 0xa4801477b46e55a1e7a3347d44f0f74e7ef else 0) else (if j = 193 then 0x8c4015c11ded134ed8d64421ae5117d8cc8 else 0)) else (if j < 225 then (if j = 224 then 0x998014579a57d3f39fcc357963158575f73 else 0) else (if j = 225 then 0xdef0e88d044d9ff6103ef5354f4e9ffce9 else 0))))) else (if j < 304 then (if j < 270 then (if j < 261 then (if j = 236 then 0xec6d080789373822398a47bff43b884b91e else 0) else (if j < 263 then (if j = 261 then 0x6283349102ef8ebebd825e18eda50dffc84 else 0) else (if j = 263 then 0x7ac014a8d0edcfff8d6d3ed7ffdd05e4cf7 else 0))) else (if j < 291 then (if j < 288 then (if j = 270 then 0x1f7c4ead334ecd0ffd18e8a314648ae010b else 0) else (if j = 288 then 0x6e0014d3a743534f1d1d4db7b594ecfd908 else 0)) else (if j < 292 then (if j = 291 then 0x8bc014d53df7cc3f9d055762ad694dea828 else 0) else (if j = 292 then 0x88c173ef6951cf5ffd6157be643958ddcdf else 0)))) else (if j < 322 then (if j < 312 then (if j < 310 then (if j = 304 then 0x7f25eb51235dbbf90cbea910638a7ffd11 else 0) else (if j = 310 then 0xbcb466b001c9f9a46e7742980de31273d1d else 0)) else (if j < 321 then (if j = 312 then 0x5703349cf9e1cc6ebde354116e7925ffcd9 else 0) else (if j = 321 then 0xe7f147db7c2ff40385ae42fff4d7354e952 else 0))) else (if j < 381 then (if j < 353 then (if j = 322 then 0x7b8183f36046d42ffd48553f049d02db126 else 0) else (if j = 353 then 0xea342657ae3bfcb26d69313ff34b8c63552 else 0)) else (if j < 406 then (if j = 381 then 0x6f80151d03db8e6f31974495bead39ea906 else 0) else (if j = 406 then 0x7d42052bff4d8d0df5364f36452554f94dc else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 381 then (if j < 354 then (if j = 353 then 0x800018f1fc9ad6e8a9c58a9879659e95204 else 0) else (if j < 373 then (if j = 354 then 0x800017bd32985ad862b98298e989809662d else 0) else (if j = 373 then 0x8000180a5471dcdafd588f5778ce139b19a else 0))) else (if j < 385 then (if j = 381 then 0x800019faa679dda5b5ae86e347223475ddd else 0) else (if j < 407 then (if j = 385 then 0x800010cf98aa477a4e836ee0e9223997958 else 0) else (if j = 407 then 0x803ff8aad8ac5e78bc375c1b6c918d9f1ac else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 67 orth unbiased (67 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 5 (fun d => checkPair 67 orth unbiased (67 + (336 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 67 pass both released edge tests. -/
theorem checked : Rows 67 68 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row067

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
