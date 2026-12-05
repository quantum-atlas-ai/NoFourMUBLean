import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row133
private def orth (j : Nat) : Nat := (if j < 253 then (if j < 189 then (if j < 156 then (if j < 135 then (if j = 134 then 0x7d40136fbf5f103e255d5b7d32317edf538 else 0) else (if j < 139 then (if j = 135 then 0xa8c014e8cfce8eae364654ccdeb946ec13c else 0) else (if j = 139 then 0x5e018393bf790d3397c1443ff1d1924fbac else 0))) else (if j < 161 then (if j = 156 then 0x17b494dfd93abff4e8cc163bb39b7f799a2 else 0) else (if j < 183 then (if j = 161 then 0x1f7a526be852fff3855233bba203c78dcf9 else 0) else (if j = 183 then 0xe4b61f14e372169db4bac95a95a0b6ffd15 else 0)))) else (if j < 217 then (if j < 196 then (if j = 189 then 0x6400128fc789cdf4438057fc9291763e3c7 else 0) else (if j < 209 then (if j = 196 then 0x73401463c64bd2eea11e42bf63753ee0166 else 0) else (if j = 209 then 0xdb9e4a7ff38bf746ce525f9c39bf06b94a else 0))) else (if j < 240 then (if j = 217 then 0xef72affca65b18ee90bde998651cb6fd8e2 else 0) else (if j < 248 then (if j = 240 then 0xec7a5f745c6d947f1106ffda11d13af90ce else 0) else (if j = 248 then 0xa70015450fcecafe4a246852bc956bf3cd5 else 0))))) else (if j < 313 then (if j < 278 then (if j < 264 then (if j = 253 then 0x7a401337bf67d09523856038e1759762b73 else 0) else (if j < 269 then (if j = 264 then 0x928433f7ea5613dca55b5d70647955ffd14 else 0) else (if j = 269 then 0x7a8014cfec4b540d891140f624e141fb136 else 0))) else (if j < 280 then (if j = 278 then 0x9c4015ad0eddd10de5876b1bec3123e68cc else 0) else (if j < 282 then (if j = 280 then 0x9141c423ff620f6d3d2d58f5d2d963fd533 else 0) else (if j = 282 then 0xf71e5abc844be43b4ea387ff2c7d14d968 else 0)))) else (if j < 355 then (if j < 328 then (if j = 313 then 0xf1b11f90635f5aee84eeff1223653cffccf else 0) else (if j < 335 then (if j = 328 then 0xe6b34ff82f6615aea538ffd8a30940f1cae else 0) else (if j = 335 then 0x2337c39fcc4f3ff498ec24f7c24bb88c576 else 0))) else (if j < 377 then (if j < 369 then (if j = 355 then 0x6720633ff203e4498eb1dbe04efa05c55e else 0) else (if j = 369 then 0x5e01a473c27bcf624fa93abc74d12f3bbff else 0)) else (if j < 387 then (if j = 377 then 0x1334f45fe7447ff3e4f926bfe29ba972152 else 0) else (if j = 387 then 0x23b8340bbe5d7ba3b5234bb5f267ff72512 else 0))))))
private def unbiased (j : Nat) : Nat := (if j = 387 then 0x800016914b976467be7e9560f6f9d874635 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 133 orth unbiased (133 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 3 (fun d => checkPair 133 orth unbiased (133 + (272 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 133 pass both released edge tests. -/
theorem checked : Rows 133 134 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row133

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
