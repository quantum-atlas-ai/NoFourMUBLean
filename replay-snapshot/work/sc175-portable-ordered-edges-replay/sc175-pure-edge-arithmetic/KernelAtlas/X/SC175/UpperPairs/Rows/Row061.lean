import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row061
private def orth (j : Nat) : Nat := (if j < 254 then (if j < 159 then (if j < 125 then (if j < 113 then (if j < 96 then (if j = 85 then 0x817ff3a8ec76faf467874219333bf646b86 else 0) else (if j = 96 then 0x303f1dd4d2c90a161270ffd36e3ce04c92a else 0)) else (if j < 116 then (if j = 113 then 0x32f97e81053ebb046598d25503b3ff56123 else 0) else (if j = 116 then 0x3e396cc8d94fbf83f5c2ffd6346b2b64cc7 else 0))) else (if j < 135 then (if j < 132 then (if j = 125 then 0x35bb2d20bed04aa54ebbffd3ae4c9e5cd24 else 0) else (if j = 132 then 0x49032d55125d4caffd5be24f76160fdd876 else 0)) else (if j < 156 then (if j = 135 then 0x8ebff5f91157fb5427547096c2c31064382 else 0) else (if j = 156 then 0x31f66ce11246ffd4d169ffd234873c58122 else 0)))) else (if j < 209 then (if j < 196 then (if j < 161 then (if j = 159 then 0x767ff4d7fe3a7873498b7bb52503bc1b956 else 0) else (if j = 161 then 0x367f0e90b945fff2e1d5ecd48217ed6f4d6 else 0)) else (if j < 205 then (if j = 196 then 0x4e401d2d6160ce9f8d05ef4da671c7d18c0 else 0) else (if j = 205 then 0x7afe94a7ff39fac355709036a4d39b1652d else 0))) else (if j < 218 then (if j < 215 then (if j = 209 then 0x33b85d90cf4c7fc4a577ffd604db6d48cdb else 0) else (if j = 215 then 0x85fff501258878c3cefb36993423aa63f52 else 0)) else (if j < 248 then (if j = 218 then 0x847e83afff4aba32f98b7c3993f3ad354fa else 0) else (if j = 248 then 0x823ff4a523527ac5975b63941463294c7c0 else 0))))) else (if j < 307 then (if j < 278 then (if j < 269 then (if j < 264 then (if j = 254 then 0x47aee8925ffc1f6059affca8f997c484d5 else 0) else (if j = 264 then 0x82801d6d4063c46f49bfef18041560fc06e else 0)) else (if j < 272 then (if j = 269 then 0x67821d416261c8ef795bffd2558574dd094 else 0) else (if j = 272 then 0x84be62dbff43bb648d6455fcd3e3e3430f4 else 0))) else (if j < 282 then (if j < 280 then (if j = 278 then 0x787ff33519657bb547794894a46fbb40fbb else 0) else (if j = 280 then 0x70c01d6d456a8c2e3567d9d433e1ebe60db else 0)) else (if j < 283 then (if j = 282 then 0x27f9de01013f3ff5512fec12944fd23ed45 else 0) else (if j = 283 then 0x84797007b1ff5307cd2e50f8ed69a148513 else 0)))) else (if j < 352 then (if j < 314 then (if j < 308 then (if j = 307 then 0x857ff4a11379fc23db253f5344a3675fbc3 else 0) else (if j = 308 then 0x7cbe546bff31b925952a6b35d4d3d41459e else 0)) else (if j < 335 then (if j = 314 then 0x847ff423dc3a3af479666efad4d7912f516 else 0) else (if j = 335 then 0x3bb9fd7cba51fff4159df7d3d2978767d19 else 0))) else (if j < 377 then (if j < 355 then (if j = 352 then 0x2d33dd115dd802562252ffcefe54c94a58a else 0) else (if j = 355 then 0x23754de12e387fb48d5affd0d5ff693e514 else 0)) else (if j < 387 then (if j = 377 then 0x2b7badd511457ff3e16df4cf632bb95b149 else 0) else (if j = 387 then 0x39fd9ec88e51ff041982eb96f28bff534f6 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j < 386 then (if j = 286 then 0x80001ae2444bd9e80237646a25e6729618b else 0) else (if j < 397 then (if j = 386 then 0x803ff38161cae21bc583872ff1fad0c248f else 0) else (if j = 397 then 0x8000167e7595592c15006a6549a9e68b987 else 0))) else (if j < 403 then (if j = 402 then 0x8000165af28dd13991cb8326193e415d18f else 0) else (if j < 405 then (if j = 403 then 0x803ff9a316ca0214d204682f975ab67c8e9 else 0) else (if j = 405 then 0x8039b85df0b4403497ff252fe5ee60782b2 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 61 orth unbiased (61 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 11 (fun d => checkPair 61 orth unbiased (61 + (336 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 61 pass both released edge tests. -/
theorem checked : Rows 61 62 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 11)] (by decide +kernel)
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
end Row061

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
