import KernelAtlas.X.SC175.T2Data
import KernelAtlas.Tangent2S

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000

namespace NoFourMUBs.KernelAtlas.X.SC175.CoverParams
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- Literal rational upper bounds on the original records at depth 3. -/
theorem level3 : T2LevelOK cfg pq t2cfg tq2 3 := by
  change
    let a := (2 : ℚ)^3/192
    let G := (2 : ℚ)^64
    let E := ((36963 : ℚ) / 549755813888)
    let eW := (6+E)*((12321 : ℚ) / 1099511627776)+E
    let Z := (268435456:ℚ)
    let piHi := ((6283185307179586477 : ℚ) / 2000000000000000000)
    let Xb := ((2198484327 : ℚ) / 1000000000)*a
    let Kbar := ((1000000001 : ℚ) / 1000000000)
    let s6Hi := ((2449489743 : ℚ) / 1000000000)
    let i6Hi := ((408248291 : ℚ) / 1000000000)
    let rH := ((15312037181 : ℚ) / 549755813888)
    let n := ((273535481 : ℚ) / 68719476736)
    let rF := ((15312037181 : ℚ) / 549755813888)
    let r := ((11029790557 : ℚ) / 549755813888)
    let D := (6:ℚ)
    let col := (2 : ℚ)
    4*piHi*a*G ≤ 9658692610769497124 ∧ 4*piHi*rH*G/D ≤ 1076072369876437741 ∧
    4*piHi*n*G ≤ 922706139664391583 ∧
    24*piHi^2*Z^2*(Kbar*Xb+rF)^2*G ≤ 4492892407911517910851914829604030171 ∧
    24*piHi^2*Z^2*(Kbar*Xb+r)^2*G ≤ 3926060094649019380294453548311057274 ∧
    4*piHi^2*Xb^2*G ≤ 6110879550182337291 ∧
    4*s6Hi*piHi^2*Z*Kbar*(3/2*a)*Xb*G ≤ 2741492821142272702110154025 ∧
    8*piHi^2*Z*Xb*rF*G ≤ 997526885609470647177968262 ∧ 8*piHi^2*Z*Xb*r*G ≤ 718553154827854550649959856 ∧
    4*piHi^2*Z*rF^2*G ≤ 151651121368972778056322693 ∧ 4*piHi^2*Z*r^2*G ≤ 78689032854310885415893801 ∧
    (20*piHi*a+8*piHi*rH*col+4*s6Hi*piHi*n+4*piHi^2*Xb^2)*eW*Z^2*G ≤ 799299786603973640540197578251 ∧
    4*piHi*a*G ≤ 9658692610769497124 ∧ 4*piHi*r*G ≤ 4650793120580685029 ∧
    24*piHi^2*Z^2*(Kbar*Xb+r)^2*G ≤ 3926060094649019380294453548311057274 ∧
    4*s6Hi*piHi^2*Z*(Kbar*(3/2*a)*Xb+(2*Xb*r+r^2)*i6Hi)*G ≤ 3538735009941995664595511839 ∧
    24*piHi^2*Z^2*(5*a*i6Hi+r)^2*G ≤ 3478869989086767695160357317337732147 ∧
    4*s6Hi*piHi^2*Z*((Xb+r)^2*i6Hi)*G ≤ 2437618929713439569828177833 ∧
    (20*piHi*a+4*s6Hi*piHi*r)*eW*Z^2*G ≤ 578330656065114046892892747616
  decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.CoverParams
