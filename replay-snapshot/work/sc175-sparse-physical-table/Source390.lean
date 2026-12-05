import KernelAtlas.X.SC175.PairReplay.PhysicalSpan

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

namespace Source390

private def o (j : Nat) : Nat :=
  (if j < 118 then (if j < 80 then (if j < 6 then (if j = 4 then 0x8f44153d07ffd165c72548559d414f40be5 else 0) else (if j < 12 then (if j = 6 then 0x78401f40dafb14747905f4519fa8994916e else 0) else (if j = 12 then 0x70c01e548ffb5b649514f2565f98ca48900 else 0))) else (if j < 100 then (if j < 94 then (if j = 80 then 0x784014a913fdd055a35f4fd1debd5a3ff9b else 0) else (if j = 94 then 0xdf2b4692ffecfded10c48cc3ffcf8f0d5f else 0)) else (if j < 111 then (if j = 100 then 0x8b416558dbffd3b51b504117ce3cfc4f3b9 else 0) else (if j = 111 then 0x7c00147d08f692a5238e52d29fa50848f78 else 0)))) else (if j < 225 then (if j < 145 then (if j = 118 then 0x86c01ea8a8fe52b4e551e1987f006e4d590 else 0) else (if j < 203 then (if j = 145 then 0x89828f7cb9f90fd40586d696af1c015ddfd else 0) else (if j = 203 then 0x9882148d04ffd195cf4d5294fe11323bbc3 else 0))) else (if j < 268 then (if j < 265 then (if j = 225 then 0x92001e98e5ff4e956137ec554e9cb2351cf else 0) else (if j = 265 then 0x7bc1c5a4f5ffd2351f3a3fd5fdcd3a4e3bc else 0)) else (if j < 270 then (if j = 268 then 0x8b0b3d593f88d4e89225fcafffd29e9d03 else 0) else (if j = 270 then 0x6d428e9ca9ee18d4ed30d8961ffc7b5b955 else 0)))))

private def u (j : Nat) : Nat :=
  (if j < 271 then (if j < 178 then (if j < 118 then (if j < 104 then (if j = 72 then 0x8000192e6e62a88629ab98e9ba1dd565112 else 0) else (if j < 105 then (if j = 104 then 0x8000191e985ba4255e1996e999cdd16393a else 0) else (if j = 105 then 0x80001961798c6208bdae9c1b0b5a0188ce5 else 0))) else (if j < 145 then (if j = 118 then 0x800016163b5ea569122c7762599a3783155 else 0) else (if j < 151 then (if j = 145 then 0x80001546836b690861d7792069b28081925 else 0) else (if j = 151 then 0x8000191a125b23775e2d9624d9d1fb61965 else 0)))) else (if j < 222 then (if j < 184 then (if j = 178 then 0x800018260a8c1b2915c595e3fb91688c0ef else 0) else (if j < 211 then (if j = 184 then 0x80001741e0a8a1a6a5eba3dc2c65f9738d0 else 0) else (if j = 211 then 0x80001865f19ba4a6b590a41a6c120d748e6 else 0))) else (if j < 236 then (if j = 222 then 0x8000187560aa9cd8c5db9e1bfc61df868b8 else 0) else (if j < 267 then (if j = 236 then 0x8000182e69861b58f98191a60b8d578ccee else 0) else (if j = 267 then 0x800018f1f0a11348fddd99e2eb917b8c0dc else 0))))) else (if j < 353 then (if j < 308 then (if j < 296 then (if j = 271 then 0x8000193b054daa0401d7992e79f1b8610fe else 0) else (if j < 304 then (if j = 296 then 0x803ff8e993ae6614d9e36fdd2a6288681ae else 0) else (if j = 304 then 0x800016468b56e63955d273e1995e6486d41 else 0))) else (if j < 321 then (if j = 308 then 0x803ff7d51db41efce0f87eeeaac9374960c else 0) else (if j < 341 then (if j = 321 then 0x800019264e859429b9a498251a4d6f8c51c else 0) else (if j = 341 then 0x803ff74643461fc9169371dafe058aa28f5 else 0)))) else (if j < 373 then (if j < 355 then (if j = 353 then 0x800018224c9e59b86d7c8963ba817e92939 else 0) else (if j < 364 then (if j = 355 then 0x803ff80a14212698aed3b75cad41915352c else 0) else (if j = 364 then 0x80001825c4a123c7f5769c1a1b1e107e51e else 0))) else (if j < 377 then (if j < 374 then (if j = 373 then 0x803ffb526666575d0876c8572acda4bd021 else 0) else (if j = 374 then 0x803ffc6c969863959e4da5541c4248351ff else 0)) else (if j < 389 then (if j = 377 then 0x803ff65e114eadb7b256c4d9ac2d7e62540 else 0) else (if j = 389 then 0x8000187158801c97a6da7cd9f9a247861a7 else 0))))))

private theorem window0 : allNat 16 (fun k => tests 390 o u (0 + k)) = true := by decide +kernel

private theorem window16 : allNat 16 (fun k => tests 390 o u (16 + k)) = true := by decide +kernel

private theorem window32 : allNat 16 (fun k => tests 390 o u (32 + k)) = true := by decide +kernel

private theorem window48 : allNat 16 (fun k => tests 390 o u (48 + k)) = true := by decide +kernel

private theorem window64 : allNat 16 (fun k => tests 390 o u (64 + k)) = true := by decide +kernel

private theorem window80 : allNat 16 (fun k => tests 390 o u (80 + k)) = true := by decide +kernel

private theorem window96 : allNat 16 (fun k => tests 390 o u (96 + k)) = true := by decide +kernel

private theorem window112 : allNat 16 (fun k => tests 390 o u (112 + k)) = true := by decide +kernel

private theorem window128 : allNat 16 (fun k => tests 390 o u (128 + k)) = true := by decide +kernel

private theorem window144 : allNat 16 (fun k => tests 390 o u (144 + k)) = true := by decide +kernel

private theorem window160 : allNat 16 (fun k => tests 390 o u (160 + k)) = true := by decide +kernel

private theorem window176 : allNat 16 (fun k => tests 390 o u (176 + k)) = true := by decide +kernel

private theorem window192 : allNat 16 (fun k => tests 390 o u (192 + k)) = true := by decide +kernel

private theorem window208 : allNat 16 (fun k => tests 390 o u (208 + k)) = true := by decide +kernel

private theorem window224 : allNat 16 (fun k => tests 390 o u (224 + k)) = true := by decide +kernel

private theorem window240 : allNat 16 (fun k => tests 390 o u (240 + k)) = true := by decide +kernel

private theorem window256 : allNat 16 (fun k => tests 390 o u (256 + k)) = true := by decide +kernel

private theorem window272 : allNat 16 (fun k => tests 390 o u (272 + k)) = true := by decide +kernel

private theorem window288 : allNat 16 (fun k => tests 390 o u (288 + k)) = true := by decide +kernel

private theorem window304 : allNat 16 (fun k => tests 390 o u (304 + k)) = true := by decide +kernel

private theorem window320 : allNat 16 (fun k => tests 390 o u (320 + k)) = true := by decide +kernel

private theorem window336 : allNat 16 (fun k => tests 390 o u (336 + k)) = true := by decide +kernel

private theorem window352 : allNat 16 (fun k => tests 390 o u (352 + k)) = true := by decide +kernel

private theorem window368 : allNat 16 (fun k => tests 390 o u (368 + k)) = true := by decide +kernel

private theorem window384 : allNat 16 (fun k => tests 390 o u (384 + k)) = true := by decide +kernel

private theorem window400 : allNat 8 (fun k => tests 390 o u (400 + k)) = true := by decide +kernel

private theorem all_pairs : allNat 408 (tests 390 o u) = true := by
  apply allNat_of_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

theorem checked : Span 390 391 := singleton ⟨o, u, all_pairs⟩

end Source390

theorem span390 : Span 390 391 := Source390.checked

#print axioms span390
run_cmd do
  for ax in ← Lean.collectAxioms ``span390 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
