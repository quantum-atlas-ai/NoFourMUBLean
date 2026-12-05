import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row138
private def orth (j : Nat) : Nat := (if j < 256 then (if j < 194 then (if j < 174 then (if j < 159 then (if j = 139 then 0x73b24d4fa4ffff2a7e95914e1cb825d7e5 else 0) else (if j = 159 then 0x9fc21d51246a086ffd5cee13d48d9fe50b5 else 0)) else (if j < 181 then (if j = 174 then 0x97801d75404d3b74c148e75535537648924 else 0) else (if j < 189 then (if j = 181 then 0x9d401573f74837c2956c91f6c4873827158 else 0) else (if j = 189 then 0x13f604f8de4cfd936bff7258513b684ffbe else 0)))) else (if j < 215 then (if j < 205 then (if j = 194 then 0x794014c3db267ae5c13e56b74583c62c95a else 0) else (if j = 205 then 0x92001c992f678cef556acf13d51dc7ea0d2 else 0)) else (if j < 221 then (if j = 215 then 0xe9b1cd4116e609d58205ffd0bd68f364517 else 0) else (if j < 253 then (if j = 221 then 0x73c2e437ff423914f51e62b763f7c53057d else 0) else (if j = 253 then 0xcb3e56cb55e7d6287ff635d900fc25af69 else 0))))) else (if j < 314 then (if j < 307 then (if j < 284 then (if j = 256 then 0x8dc17473ff4839d4112379ba83c3602fd64 else 0) else (if j = 284 then 0x9840ec94ef60ff63a988ffd753b318664ee else 0)) else (if j < 308 then (if j = 307 then 0xe8f80e00e4ffcf43f9abe950adc1867747e else 0) else (if j < 311 then (if j = 308 then 0xa900fe31a258085ffceef993244913f84e3 else 0) else (if j = 311 then 0x9480ad6152453f84b91bffd0a51f4b4a53b else 0)))) else (if j < 349 then (if j < 341 then (if j = 314 then 0x8f00fd61455a8e6ffd14decc0621f9d98de else 0) else (if j = 341 then 0x7a41052fff2dba25cceb6ab4f527af161b7 else 0)) else (if j < 369 then (if j = 349 then 0x830014a3cb4139150d35637ae4a3613ad52 else 0) else (if j < 380 then (if j = 369 then 0xc719325026b7bd433bf3c13949b9746bff else 0) else (if j = 380 then 0x74c01dd95847bab49543de90d4b7ab4e568 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 396 then (if j < 379 then (if j < 349 then (if j = 308 then 0x800017f98588e8d9517a5663f7de497aa3d else 0) else (if j < 373 then (if j = 349 then 0x800018d20d8215f8065666df67cde2a2611 else 0) else (if j = 373 then 0x803ff4aede5a60b9be138b9eeb16026518a else 0))) else (if j < 380 then (if j = 379 then 0x80001ab3020ba5ca752a74e57881fe73de9 else 0) else (if j < 386 then (if j = 380 then 0x800015cab57f9bf97dbd5de777edb598dfe else 0) else (if j = 386 then 0x800016451cb41f2a9deb5d5ef7a9ddb3209 else 0)))) else (if j < 403 then (if j < 397 then (if j = 396 then 0x80001a2e42acd23965047d23591da88fda8 else 0) else (if j < 400 then (if j = 397 then 0x8000155a7469646b856b60a5c6023b94e14 else 0) else (if j = 400 then 0x80001625d5692cdb3963889996a9f29aa40 else 0))) else (if j < 404 then (if j = 403 then 0x803ff6afcca459905e48aa56c4320eba5e7 else 0) else (if j < 407 then (if j = 404 then 0x803569026873801b2abe272d16e270702ac else 0) else (if j = 407 then 0x8000180281ab1b9b1c536ba2fa39c6879b1 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 138 orth unbiased (138 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 14 (fun d => checkPair 138 orth unbiased (138 + (256 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 138 pass both released edge tests. -/
theorem checked : Rows 138 139 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row138

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
