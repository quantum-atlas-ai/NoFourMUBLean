import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row160
private def orth (j : Nat) : Nat := (if j < 261 then (if j < 182 then (if j < 178 then (if j < 172 then (if j = 168 then 0x85c2c40b7648d683fbff47f5332d5978f87 else 0) else (if j = 172 then 0xa1c17577604a170ee4f23e7ff5311cc4d8d else 0)) else (if j < 180 then (if j = 178 then 0xfffb3757e12cbb440ce236fb755bec31966 else 0) else (if j = 180 then 0xab413237726e15f417e552bff2c97c4776b else 0))) else (if j < 224 then (if j < 193 then (if j = 182 then 0x9e82f367886195b2ffff46bc13fd2e51fb1 else 0) else (if j = 193 then 0x968016a54af8987cc87154683d7cdfb451d else 0)) else (if j < 225 then (if j = 224 then 0x938473b768545314afff4b783219b873b45 else 0) else (if j < 236 then (if j = 225 then 0x126a7e6ca15a61ad5cebdd0c959531ffd2e else 0) else (if j = 236 then 0xf8b107d3ae32bac36d0d38fff4eb913517f else 0))))) else (if j < 301 then (if j < 270 then (if j < 263 then (if j = 261 then 0x6ac1a4e51cffd0cdd52b6a5cacb4f3eb4c1 else 0) else (if j = 263 then 0x85801540faf6d41e0d164e5bef30eac9d2b else 0)) else (if j < 288 then (if j = 270 then 0xcfbdffcea5894ceecaee65ac53c67f3937 else 0) else (if j < 292 then (if j = 288 then 0x750014e3c648193d6cf44db245c8effe94b else 0) else (if j = 292 then 0x9180138f9a55d3bec14153bcb42d45dd522 else 0)))) else (if j < 312 then (if j < 304 then (if j = 301 then 0xe71deb4066726c11bffe454c2d4f1757a8 else 0) else (if j = 304 then 0xe6d6e50f951240d04aed4c9c724f7ffd52 else 0)) else (if j < 322 then (if j = 312 then 0x5d8014d8fdf4ce8df1966092ade911f54f4 else 0) else (if j < 373 then (if j = 322 then 0x8200141f8646184ee51f527cf4bcebdd958 else 0) else (if j = 373 then 0xaa06239b69639683afcf48fff3497d58f2d else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 353 then (if j = 322 then 0x8000164dd596e566b23a89d91935de67a7f else 0) else (if j < 379 then (if j = 353 then 0x80001961f2a2168769ec991a98f97e76a5c else 0) else (if j = 379 then 0x8035bab383005e2a1d68486dba216059ab6 else 0))) else (if j < 404 then (if j = 385 then 0x80001277399cc949daac801cd9321c7b5df else 0) else (if j < 407 then (if j = 404 then 0x803ff8d93569878eeebc5a2bd6fedb61dba else 0) else (if j = 407 then 0x803c5872dba9a11944015c1bdb3dbb981e9 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 160 orth unbiased (160 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 8 (fun d => checkPair 160 orth unbiased (160 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 160 pass both released edge tests. -/
theorem checked : Rows 160 161 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row160

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
