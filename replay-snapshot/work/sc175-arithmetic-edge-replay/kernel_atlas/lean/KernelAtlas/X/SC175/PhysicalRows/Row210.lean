import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row210

private def orth (j : Nat) : Nat := (if j < 184 then (if j < 100 then (if j < 46 then (if j < 7 then (if j < 6 then (if j = 4 then 0x82c053fd62e4cf545fff47cefed1573ffe8 else 0) else (if j = 6 then 0x5e801f5172e4d6758060f946af1d354699a else 0)) else (if j < 12 then (if j = 7 then 0x7100840d0f577ed2abfa00573837705cf9d else 0) else (if j = 12 then 0x58401e0508e35ed554a8f68cbf5d3b45933 else 0))) else (if j < 80 then (if j < 72 then (if j = 46 then 0x9e8116a520457b229fc828d6046fae4d7ff else 0) else (if j = 72 then 0x14387625bfe5d33ef43142904ffc9ff5d7e else 0)) else (if j < 94 then (if j = 80 then 0x6981b40994d0ce94fbff580c0f81734a764 else 0) else (if j = 94 then 0x1a2e066630d3d4fd5c4344574ffcd1e850b else 0)))) else (if j < 118 then (if j < 105 then (if j < 104 then (if j = 100 then 0x804154ed36d614b3b7ff45d39f1d0e52b91 else 0) else (if j = 104 then 0xcb325ea4ae04b6d24bc530eeffd23e2d19 else 0)) else (if j < 111 then (if j = 105 then 0xdf77943397594fe3efff4a3798815b19b7e else 0) else (if j = 111 then 0x708354217dcdd37453f95c4f2ffd2451b34 else 0))) else (if j < 145 then (if j < 141 then (if j = 118 then 0x6d001d894ad5582648ebda4e5dc52f509d0 else 0) else (if j = 141 then 0x94c0952d6c31bb13cbe0460c3523d741fff else 0)) else (if j < 151 then (if j = 145 then 0x6dc01f4d37df133580e7d18a6e1ccc61a3b else 0) else (if j < 178 then (if j = 151 then 0xeb445825dda91bd7c5e40d71f88d4ffcd7 else 0) else (if j = 178 then 0x828014212740bf83abed1a130777b03ffdd else 0)))))) else (if j < 270 then (if j < 222 then (if j < 203 then (if j < 197 then (if j = 184 then 0xf23123875a4511a667ff4efb85012436fcd else 0) else (if j = 197 then 0xf4eec33f1c4a115883b954f7d2998d3fbff else 0)) else (if j < 211 then (if j = 203 then 0x8dc1138d61d91214dfff5e10af412d3ab97 else 0) else (if j = 211 then 0xe3f724e36f4611a4a3ff457e5681063e767 else 0))) else (if j < 236 then (if j < 225 then (if j = 222 then 0xf2f252af835b4bd6abff5f359595b9123c6 else 0) else (if j = 225 then 0x77801dd1a6db12e6c09ceb8add5d7a35dfe else 0)) else (if j < 265 then (if j = 236 then 0x688012fd78467d13abf5248c68bba150798 else 0) else (if j < 267 then (if j = 265 then 0x6cc074d158db90640bff3ecfff394954f9c else 0) else (if j = 267 then 0x8f4224f13d4d7c930fc61197c6d34850fff else 0))))) else (if j < 330 then (if j < 304 then (if j < 271 then (if j = 270 then 0x54c19e4106de5bd5c0c3d74c8ffceb5b982 else 0) else (if j = 271 then 0xe3a256dc9e70c8f34aa63867ffcebe2597 else 0)) else (if j < 321 then (if j = 304 then 0x76c01e6db3c9cf26d0e5dd08bc7d4a52a4e else 0) else (if j = 321 then 0x7180126d7451be03cfd70f12997b4c4d3bd else 0))) else (if j < 354 then (if j < 353 then (if j = 330 then 0xf37303e7ac4b8a262fff40fc45998c1ffc8 else 0) else (if j = 353 then 0x804015095e4a79b307db281206bf8557bae else 0)) else (if j < 359 then (if j = 354 then 0x9b8426394c3dfa8357b12f1495877848bff else 0) else (if j < 364 then (if j = 359 then 0x19f71661d2eb14ce101a25987f24c2ffd59 else 0) else (if j = 364 then 0xe8b4f35b5b59cf45d3ff60bb2629462d348 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 398 then (if j < 353 then (if j = 297 then 0x800016822383e7951272881fd52a7d62a92 else 0) else (if j < 386 then (if j = 353 then 0x8000193e6c981888115a925f876de3831f5 else 0) else (if j = 386 then 0x803ff6a62a989de8d9b85f968749e2c9242 else 0))) else (if j < 404 then (if j = 398 then 0x8038d885f6725a4ffc7d5697c51e2bdfa3b else 0) else (if j < 406 then (if j = 404 then 0x803ff9e62f778b1cd195681426fb235eac3 else 0) else (if j = 406 then 0x803b58daa093401d358f26a8479186a4ae8 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 210 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 210 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 210 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 210 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 210 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 210 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 210 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 210 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 210 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 210 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 210 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 210 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 210 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 210 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 210 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 210 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 210 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 210 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 210 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 210 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 210 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 210 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 210 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 210 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 210 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 210 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 210. -/
theorem checked : Rows 210 211 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row210

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
