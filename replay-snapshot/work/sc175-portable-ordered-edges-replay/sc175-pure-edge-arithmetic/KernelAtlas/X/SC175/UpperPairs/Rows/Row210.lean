import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row210
private def orth (j : Nat) : Nat := (if j < 271 then (if j < 236 then (if j < 222 then (if j = 211 then 0xe3f724e36f4611a4a3ff457e5681063e767 else 0) else (if j < 225 then (if j = 222 then 0xf2f252af835b4bd6abff5f359595b9123c6 else 0) else (if j = 225 then 0x77801dd1a6db12e6c09ceb8add5d7a35dfe else 0))) else (if j < 267 then (if j < 265 then (if j = 236 then 0x688012fd78467d13abf5248c68bba150798 else 0) else (if j = 265 then 0x6cc074d158db90640bff3ecfff394954f9c else 0)) else (if j < 270 then (if j = 267 then 0x8f4224f13d4d7c930fc61197c6d34850fff else 0) else (if j = 270 then 0x54c19e4106de5bd5c0c3d74c8ffceb5b982 else 0)))) else (if j < 353 then (if j < 321 then (if j < 304 then (if j = 271 then 0xe3a256dc9e70c8f34aa63867ffcebe2597 else 0) else (if j = 304 then 0x76c01e6db3c9cf26d0e5dd08bc7d4a52a4e else 0)) else (if j < 330 then (if j = 321 then 0x7180126d7451be03cfd70f12997b4c4d3bd else 0) else (if j = 330 then 0xf37303e7ac4b8a262fff40fc45998c1ffc8 else 0))) else (if j < 359 then (if j < 354 then (if j = 353 then 0x804015095e4a79b307db281206bf8557bae else 0) else (if j = 354 then 0x9b8426394c3dfa8357b12f1495877848bff else 0)) else (if j < 364 then (if j = 359 then 0x19f71661d2eb14ce101a25987f24c2ffd59 else 0) else (if j = 364 then 0xe8b4f35b5b59cf45d3ff60bb2629462d348 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 398 then (if j < 353 then (if j = 297 then 0x800016822383e7951272881fd52a7d62a92 else 0) else (if j < 386 then (if j = 353 then 0x8000193e6c981888115a925f876de3831f5 else 0) else (if j = 386 then 0x803ff6a62a989de8d9b85f968749e2c9242 else 0))) else (if j < 404 then (if j = 398 then 0x8038d885f6725a4ffc7d5697c51e2bdfa3b else 0) else (if j < 406 then (if j = 404 then 0x803ff9e62f778b1cd195681426fb235eac3 else 0) else (if j = 406 then 0x803b58daa093401d358f26a8479186a4ae8 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 210 orth unbiased (210 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 210 orth unbiased (210 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 210 orth unbiased (210 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 210 orth unbiased (210 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 210 orth unbiased (210 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 210 orth unbiased (210 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 210 orth unbiased (210 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 210 orth unbiased (210 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 210 orth unbiased (210 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 210 orth unbiased (210 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 210 orth unbiased (210 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 210 orth unbiased (210 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 6 (fun d => checkPair 210 orth unbiased (210 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 210 pass both released edge tests. -/
theorem checked : Rows 210 211 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row210

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
