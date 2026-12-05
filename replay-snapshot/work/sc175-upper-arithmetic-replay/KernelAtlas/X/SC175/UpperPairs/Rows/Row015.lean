import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row015
private def orth (j : Nat) : Nat := (if j < 194 then (if j < 120 then (if j < 79 then (if j < 24 then (if j < 23 then (if j = 18 then 0x9b401e218d490d0f4127f70de63581ddcc2 else 0) else (if j = 23 then 0x6b401e893b38bc13fd82ec4fd4f7af5a4fd else 0)) else (if j < 47 then (if j = 24 then 0x93401d95ba4f113ddd1ce050b62568dad18 else 0) else (if j = 47 then 0xe2f2129791e20017167c6af50e59ba28515 else 0))) else (if j < 86 then (if j < 85 then (if j = 79 then 0xe79d3e91b41bff3c3f6631452b7fc383a5 else 0) else (if j = 85 then 0xf5ef2d64a1db0d558a63ffd32e5cdb53910 else 0)) else (if j < 103 then (if j = 86 then 0x6e401ee8fb3efc34d15ae45384a7ec48cff else 0) else (if j = 103 then 0x5c81924bd73f3aa5a1884b7bb41fff4ace5 else 0)))) else (if j < 152 then (if j < 135 then (if j < 131 then (if j = 120 then 0x8bc01e3d0c39bee4896effd22587864accd else 0) else (if j = 131 then 0x788448e967bfe28fc63c16c2d3f94dbc1 else 0)) else (if j < 139 then (if j = 135 then 0xe5b2ce1d15ffc9254d80e0ce9f19b4508d9 else 0) else (if j = 139 then 0x22fff5413f2d3e5447c78211a3373149bba else 0))) else (if j < 174 then (if j < 159 then (if j = 152 then 0x7b801537e724fb4539376eb5660fa20a1a3 else 0) else (if j = 159 then 0x90c01dd94458c93ed19be81594d587f008b else 0)) else (if j < 181 then (if j = 174 then 0x7fc01e114235faa59952e2d236139f41928 else 0) else (if j < 189 then (if j = 181 then 0x820014b7c937f9b41d897b76857b8a22d37 else 0) else (if j = 189 then 0x257c15450b2b7e7447ff9394f263323a7b0 else 0)))))) else (if j < 307 then (if j < 248 then (if j < 215 then (if j < 205 then (if j = 194 then 0x5f01a42fa817fb172574457745efff30d3a else 0) else (if j = 205 then 0x81401d0155554f2de9aac3965559b2f0cc2 else 0)) else (if j < 221 then (if j = 215 then 0xe8eced510bf04955b1e0ffcefde146564fb else 0) else (if j = 221 then 0x5a84331fe137b936395851b81463ff33555 else 0))) else (if j < 256 then (if j < 253 then (if j = 248 then 0xdcb6ddf0e7ffcf85c535da52bda2265bc6f else 0) else (if j = 253 then 0x1c7a15b8d83efef347ff85da61478148f4e else 0)) else (if j < 278 then (if j = 256 then 0x73401357f9377c253148677be463b728934 else 0) else (if j < 284 then (if j = 278 then 0xf777ce30a1fd8ca575b6ffd16e55685cc7d else 0) else (if j = 284 then 0x80401d74e64e3e347d84fe1384cf485d8e0 else 0))))) else (if j < 323 then (if j < 311 then (if j < 308 then (if j = 307 then 0xe5b15dd0eaffce1481a2ed100dc1b06e073 else 0) else (if j = 308 then 0x97801e81b8460b1ebd2eeb1454bd08fe4df else 0)) else (if j < 314 then (if j = 311 then 0x7e001e19522ffea5951bfa0e05f38240d37 else 0) else (if j = 314 then 0x7e401de15747d0fee14bd30e1605f5e48cb else 0))) else (if j < 349 then (if j < 341 then (if j = 323 then 0xe176606fb6ffc1d8520056f8ff09cb2ccd6 else 0) else (if j = 341 then 0x6001a437ee1fbb06ad2b5475f54bff161a6 else 0)) else (if j < 369 then (if j = 349 then 0x678013b7ba2f7b064d594dbbb50bae3cd2a else 0) else (if j < 380 then (if j = 369 then 0x1f3773d9274a3cc50fac5c1154b7603bfff else 0) else (if j = 380 then 0x5e801ea161313ad54d33db4e652fdf49160 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 380 then (if j < 341 then (if j < 308 then (if j = 86 then 0x800016820c88a1080a20646629ddd87cdcb else 0) else (if j < 330 then (if j = 308 then 0x800017a57c8f2889717c5de1e95a6862e22 else 0) else (if j = 330 then 0x803ff762907ed7471e629f98e6ce2b9cda4 else 0))) else (if j < 349 then (if j = 341 then 0x800019b56e86a199fd727e1e9935b4921d5 else 0) else (if j < 379 then (if j = 349 then 0x800019a6277d56771a4e7f5d3995cf80df8 else 0) else (if j = 379 then 0x80001b872209e5da1cf27de41942495d5b9 else 0)))) else (if j < 400 then (if j < 391 then (if j = 380 then 0x800015c2be885bf911ae69a82995ba801ba else 0) else (if j < 396 then (if j = 391 then 0x80001b05d90c7aa711c78898868a2a91e43 else 0) else (if j = 396 then 0x800019ce36bbd18990ed76234a35c584591 else 0))) else (if j < 403 then (if j < 401 then (if j = 400 then 0x80001629ea6ead7ab54e89d9b7aded8da30 else 0) else (if j = 401 then 0x803ff266e5869af7b6cc987ee89d02658f2 else 0)) else (if j < 407 then (if j = 403 then 0x803ff69fc89e1c00ce27b554162609acda5 else 0) else (if j = 407 then 0x800017566db65ccb48476063aa85e4839b3 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 15 orth unbiased (15 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 9 (fun d => checkPair 15 orth unbiased (15 + (384 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 15 pass both released edge tests. -/
theorem checked : Rows 15 16 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window384
end Row015

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
