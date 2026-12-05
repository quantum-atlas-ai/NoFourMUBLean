import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row321

private def orth (j : Nat) : Nat := (if j < 200 then (if j < 78 then (if j < 59 then (if j < 14 then (if j = 2 then 0xf37c293ff42f7260d5d53bde333c64512e else 0) else (if j = 14 then 0x827ffdd92ade5044a1bbe6d3fe050a62d0f else 0)) else (if j < 67 then (if j = 59 then 0x26f4ed8d2663bb044927ffd644d2fd56d12 else 0) else (if j < 75 then (if j = 67 then 0x1871442fff4d7354e9527db7c2ff40385ae else 0) else (if j = 75 then 0x25fb7ffd1c52f9149ce2e952145be13dd4d else 0)))) else (if j < 124 then (if j < 117 then (if j = 78 then 0x82bcedf90357530ffcf3e049856dfed9d27 else 0) else (if j = 117 then 0x15373ffced66b8f32921f0da744bc8454a7 else 0)) else (if j < 136 then (if j = 124 then 0x1fb58fb4f769f4140533cc17c32bff51944 else 0) else (if j < 144 then (if j = 136 then 0x7cbefe410c5fcf2ffcf5ee0e04519de5d20 else 0) else (if j = 144 then 0x8cbdddf18454110ffca0f6ca35dd52da94f else 0))))) else (if j < 237 then (if j < 210 then (if j < 208 then (if j = 200 then 0xeb2cffcbf757782c944df1c32f7f0528cb else 0) else (if j = 208 then 0x86bcbde15d540dbffd02f68f85712ae610f else 0)) else (if j < 230 then (if j = 210 then 0x8e8010f12997b4c4d3bd26d7451be03cfd7 else 0) else (if j < 235 then (if j = 230 then 0x68c0136d218a7373c3b4459d632bb149775 else 0) else (if j = 235 then 0x753ffd70c2d3d3a4723dee1a1cf0c0740db else 0)))) else (if j < 266 then (if j < 247 then (if j = 237 then 0x1aaf433bff4b73558d6e67351307c63cd99 else 0) else (if j < 258 then (if j = 247 then 0x1a79effd0d553a82f13cefd1031ff55591f else 0) else (if j = 258 then 0x11749e68db6b3ca36d39ffd8f38f5c584d2 else 0))) else (if j < 384 then (if j = 266 then 0xe2e42b7ff5a7504757f753b02877748544 else 0) else (if j < 388 then (if j = 384 then 0x793ffde8ecdb0d448e36fb964e048a62119 else 0) else (if j = 388 then 0x116f51dbff57b575d5624dbbe2a7ee4d142 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 344 then (if j < 162 then (if j < 75 then (if j = 59 then 0x800018c640869259d1dc64a896d96ea7226 else 0) else (if j < 117 then (if j = 75 then 0x800015fa936b1e1a55cd7569368d24b1e0a else 0) else (if j = 117 then 0x8000169ddd685dfa2e71712546a538ac656 else 0))) else (if j < 247 then (if j < 200 then (if j = 162 then 0x800015de7d8de485822c6d6ba79d9a7f613 else 0) else (if j = 200 then 0x800015e1c88ca0d84271792427712aa264b else 0)) else (if j < 327 then (if j = 247 then 0x80001712848e1c3781dd7668f76d26a3e09 else 0) else (if j = 327 then 0x803ffcf5f0c1db43c128705c9456468a6f1 else 0)))) else (if j < 390 then (if j < 365 then (if j = 344 then 0x800017c656679c09bdeb8ea6c78150a359c else 0) else (if j < 366 then (if j = 365 then 0x803ff971c87166049a91731e250dda8e2fd else 0) else (if j = 366 then 0x8000175e67571db8467b72e476099b98271 else 0))) else (if j < 402 then (if j < 394 then (if j = 390 then 0x8000198251a4d6f8c51c9264e859429b9a4 else 0) else (if j = 394 then 0x803ff7afa0808696f24d1db5b561fc80ad8 else 0)) else (if j < 407 then (if j = 402 then 0x803ffcd1dd6b4608a6b9e5695490f8baccf else 0) else (if j = 407 then 0x803cc59a728858bffc7c54e09401e9f05f9 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 321 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 321 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 321 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 321 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 321 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 321 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 321 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 321 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 321 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 321 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 321 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 321 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 321 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 321 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 321 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 321 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 321 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 321 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 321 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 321 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 321 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 321 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 321 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 321 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 321 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 321 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 321. -/
theorem checked : Rows 321 322 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row321

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
