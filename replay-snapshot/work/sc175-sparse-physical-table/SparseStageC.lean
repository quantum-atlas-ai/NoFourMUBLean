import KernelAtlas.X.SC175.CoverH2
import KernelAtlas.X.SC175.ColorCertificate.Released
import KernelAtlas.X.SC175.PairReplay.PhysicalTables
import KernelAtlas.StageCK2B

/-! return X (F6, rho = 175001/1000000): the Stage C certificate with the v2 tangent test and the joint edge test (generated). -/

namespace NoFourMUBs.KernelAtlas.X.SC175

open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

set_option maxHeartbeats 0 in
/-- **Stage C for return X (F6, rho = 175001/1000000)**, for any radii under the bars. -/
noncomputable def stageC2Sparse {rH n r rF K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z, cnorm (Qop ((1 / (2 * Real.pi)) • Pmat tab.pq) z) ≤ K * cnorm z)
    (hKb : K ≤ pq.Kbar) (hr : r ≤ pq.rbar) (hrF : rF ≤ pq.rFbar) (hrH : rH ≤ tq2.rHbar) (hn : n ≤ tq2.nbar) :
    StageCCert ((1 / (2 * Real.pi)) • Pmat tab.pq) (Tmat tcfg2 tq2) rH n r rF :=
  let HO := Classical.choose PairReplay.physical_tables
  let rest := Classical.choose_spec PairReplay.physical_tables
  let HU := Classical.choose rest
  have small : labsSmall labs2 = true := by decide +kernel
  stageCK2B (tb := tab) (c := cfg) (pq := pq) (t := t2cfg) (tq := tq2) (labs := labs2) (oR := oR2) (uR := uR2)
    (HO := HO) (HU := HU) (coverT2 hK0 hK hKb hr hrF hrH hn) parOK t2parOK tabOK labs2OK small (Classical.choose_spec rest)
    ColorCertificate.noTwoReleased hK0 hK hKb hr hrF hrH hn

end NoFourMUBs.KernelAtlas.X.SC175
