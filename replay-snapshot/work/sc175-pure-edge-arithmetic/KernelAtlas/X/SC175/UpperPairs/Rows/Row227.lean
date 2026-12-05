import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row227
private def orth (j : Nat) : Nat := (if j < 280 then (if j < 256 then (if j < 253 then (if j = 240 then 0xdbb8fe5d1244bdb5411bffcef45f6650952 else 0) else (if j < 254 then (if j = 253 then 0x7e3ffe40f5fa4bc5c964eb918ef15f42915 else 0) else (if j = 254 then 0xf5729499a51ef62567ff9b9283d3153bb73 else 0))) else (if j < 264 then (if j = 256 then 0x7ebffda5a34fd52d7506c60e361d8fda985 else 0) else (if j < 269 then (if j = 264 then 0xa90014dfa328f826e1495d32d5b3be1f5b8 else 0) else (if j = 269 then 0x7d401453492935691d622e33a5c3eb439a6 else 0)))) else (if j < 328 then (if j < 296 then (if j = 280 then 0x9f4013dfc845764681275b78840b98319ac else 0) else (if j < 313 then (if j = 296 then 0xd7f77f450849b8655925d6d6a43fff41d25 else 0) else (if j = 313 then 0xe2745e156b30fd65d102ffcca5d35442965 else 0))) else (if j < 361 then (if j = 328 then 0xd2f4cd8935473c853538ffd375c32248118 else 0) else (if j < 396 then (if j = 361 then 0xf8f022e5623df9057bff6d91449b732f7df else 0) else (if j = 396 then 0x87bdbe211cffcaa5b547f10ede01a34dcf4 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 361 then (if j = 341 then 0x800017919a85eb78d181615f793e5560260 else 0) else (if j < 386 then (if j = 361 then 0x800017b26d641979123c7ae22991ad82dd7 else 0) else (if j = 386 then 0x8000150594b066d7b61165dff98e395be5e else 0))) else (if j < 393 then (if j = 392 then 0x803fc8e89afcd2858aaf385f3ffe44439dc else 0) else (if j < 406 then (if j = 393 then 0x803f87df6d3fb124d15891bff868c45c16c else 0) else (if j = 406 then 0x803ba979dcad401cbde170ecb77ea953d9b else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 227 orth unbiased (227 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 227 orth unbiased (227 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 227 orth unbiased (227 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 227 orth unbiased (227 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 227 orth unbiased (227 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 227 orth unbiased (227 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 227 orth unbiased (227 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 227 orth unbiased (227 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 227 orth unbiased (227 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 227 orth unbiased (227 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 227 orth unbiased (227 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 5 (fun d => checkPair 227 orth unbiased (227 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 227 pass both released edge tests. -/
theorem checked : Rows 227 228 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row227

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
