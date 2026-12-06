import KernelAtlas.Seed2Check.CachedLabels.Data0000
import KernelAtlas.Seed2Check.CachedLabels.Data0016
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed2Check.CachedLabels
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs
open NoFourMUBs.KernelAtlas.CachedJoint (Packed pack labelData)
def cache (i : Nat) : Packed := if 0 ≤ i ∧ i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then entry0000 else entry0001) else (if i < 3 then entry0002 else entry0003)) else (if i < 6 then (if i < 5 then entry0004 else entry0005) else (if i < 7 then entry0006 else entry0007))) else (if i < 12 then (if i < 10 then (if i < 9 then entry0008 else entry0009) else (if i < 11 then entry0010 else entry0011)) else (if i < 14 then (if i < 13 then entry0012 else entry0013) else (if i < 15 then entry0014 else entry0015)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then entry0016 else entry0017) else (if i < 19 then entry0018 else entry0019)) else (if i < 22 then (if i < 21 then entry0020 else entry0021) else (if i < 23 then entry0022 else entry0023))) else (if i < 28 then (if i < 26 then (if i < 25 then entry0024 else entry0025) else (if i < 27 then entry0026 else entry0027)) else (if i < 30 then (if i < 29 then entry0028 else entry0029) else (if i < 31 then entry0030 else entry0031))))) else ⟨false, [], [], [], [], []⟩
def binding (i : Nat) : Bool := decide (cache i = pack (labelData tab cfg t2cfg (labs2.getD i labD)))

end NoFourMUBs.KernelAtlas.Seed2Check.CachedLabels
