import Init.Data.Rat.Basic
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 0

local notation "ℚ" => Rat

namespace NoFourMUBs.KernelAtlas.X.SC175.AuditLiteral

/-- Check a closed rational proposition from the original SC175 parameters. -/
theorem scalar_bounds :
  (((36963 : ℚ) / 549755813888) * (12+((36963 : ℚ) / 549755813888)) * (268435456:ℚ)^2 ≤ 58137772358) ∧
    (((36963 : ℚ) / 549755813888) * 268435456 ≤ 19) ∧ (0 < (6:ℚ)) ∧ (0 ≤ ((15312037181 : ℚ) / 549755813888)) ∧ (0 ≤ ((273535481 : ℚ) / 68719476736)) := by
  decide +kernel

/-- Check a closed rational proposition from the original SC175 parameters. -/
theorem nonnegative_bar :
  0 ≤ ((1000000001 : ℚ) / 1000000000) := by
  decide +kernel

/-- Check a closed rational proposition from the original SC175 parameters. -/
theorem level0 :
      let a := (2 : ℚ)^0/192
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
    4*piHi*a*G ≤ 1207336576346187141 ∧ 4*piHi*rH*G/D ≤ 1076072369876437741 ∧
    4*piHi*n*G ≤ 922706139664391583 ∧
    24*piHi^2*Z^2*(Kbar*Xb+rF)^2*G ≤ 486361348394730170488459763474026775 ∧
    24*piHi^2*Z^2*(Kbar*Xb+r)^2*G ≤ 312682848855903308025805090765981918 ∧
    4*piHi^2*Xb^2*G ≤ 95482492971599021 ∧
    4*s6Hi*piHi^2*Z*Kbar*(3/2*a)*Xb*G ≤ 42835825330348010970471157 ∧
    8*piHi^2*Z*Xb*rF*G ≤ 124690860701183830897246033 ∧ 8*piHi^2*Z*Xb*r*G ≤ 89819144353481818831244982 ∧
    4*piHi^2*Z*rF^2*G ≤ 151651121368972778056322693 ∧ 4*piHi^2*Z*r^2*G ≤ 78689032854310885415893801 ∧
    (20*piHi*a+8*piHi*rH*col+4*s6Hi*piHi*n+4*piHi^2*Xb^2)*eW*Z^2*G ≤ 331560311442101242337965948882 ∧
    4*piHi*a*G ≤ 1207336576346187141 ∧ 4*piHi*r*G ≤ 4650793120580685029 ∧
    24*piHi^2*Z^2*(Kbar*Xb+r)^2*G ≤ 312682848855903308025805090765981918 ∧
    4*s6Hi*piHi^2*Z*(Kbar*(3/2*a)*Xb+(2*Xb*r+r^2)*i6Hi)*G ≤ 211344002774351975248014134 ∧
    24*piHi^2*Z^2*(5*a*i6Hi+r)^2*G ≤ 296642020357260030744548197711586092 ∧
    4*s6Hi*piHi^2*Z*((Xb+r)^2*i6Hi)*G ≤ 194139064020780786267274540 ∧
    (20*piHi*a+4*s6Hi*piHi*r)*eW*Z^2*G ≤ 168878145028833726528585937750 := by
  decide +kernel

/-- Check a closed rational proposition from the original SC175 parameters. -/
theorem level1 :
      let a := (2 : ℚ)^1/192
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
    4*piHi*a*G ≤ 2414673152692374281 ∧ 4*piHi*rH*G/D ≤ 1076072369876437741 ∧
    4*piHi*n*G ≤ 922706139664391583 ∧
    24*piHi^2*Z^2*(Kbar*Xb+rF)^2*G ≤ 811034334044358233972388419068751786 ∧
    24*piHi^2*Z^2*(Kbar*Xb+r)^2*G ≤ 581191003973578276067618516562860066 ∧
    4*piHi^2*Xb^2*G ≤ 381929971886396081 ∧
    4*s6Hi*piHi^2*Z*Kbar*(3/2*a)*Xb*G ≤ 171343301321392043881884627 ∧
    8*piHi^2*Z*Xb*rF*G ≤ 249381721402367661794492066 ∧ 8*piHi^2*Z*Xb*r*G ≤ 179638288706963637662489964 ∧
    4*piHi^2*Z*rF^2*G ≤ 151651121368972778056322693 ∧ 4*piHi^2*Z*r^2*G ≤ 78689032854310885415893801 ∧
    (20*piHi*a+8*piHi*rH*col+4*s6Hi*piHi*n+4*piHi^2*Xb^2)*eW*Z^2*G ≤ 392829097024693291810863341696 ∧
    4*piHi*a*G ≤ 2414673152692374281 ∧ 4*piHi*r*G ≤ 4650793120580685029 ∧
    24*piHi^2*Z^2*(Kbar*Xb+r)^2*G ≤ 581191003973578276067618516562860066 ∧
    4*s6Hi*piHi^2*Z*(Kbar*(3/2*a)*Xb+(2*Xb*r+r^2)*i6Hi)*G ≤ 429670623244784436474829723 ∧
    24*piHi^2*Z^2*(5*a*i6Hi+r)^2*G ≤ 537721365634395097687817548791991324 ∧
    4*s6Hi*piHi^2*Z*((Xb+r)^2*i6Hi)*G ≤ 360850868230499680551871348 ∧
    (20*piHi*a+4*s6Hi*piHi*r)*eW*Z^2*G ≤ 227371360891159486580629767731 := by
  decide +kernel

/-- Check a closed rational proposition from the original SC175 parameters. -/
theorem level2 :
      let a := (2 : ℚ)^2/192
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
    4*piHi*a*G ≤ 4829346305384748562 ∧ 4*piHi*rH*G/D ≤ 1076072369876437741 ∧
    4*piHi*n*G ≤ 922706139664391583 ∧
    24*piHi^2*Z^2*(Kbar*Xb+rF)^2*G ≤ 1708068899624955974651096369824905853 ∧
    24*piHi^2*Z^2*(Kbar*Xb+r)^2*G ≤ 1365895908490269825862096007723320408 ∧
    4*piHi^2*Xb^2*G ≤ 1527719887545584323 ∧
    4*s6Hi*piHi^2*Z*Kbar*(3/2*a)*Xb*G ≤ 685373205285568175527538507 ∧
    8*piHi^2*Z*Xb*rF*G ≤ 498763442804735323588984131 ∧ 8*piHi^2*Z*Xb*r*G ≤ 359276577413927275324979928 ∧
    4*piHi^2*Z*rF^2*G ≤ 151651121368972778056322693 ∧ 4*piHi^2*Z*r^2*G ≤ 78689032854310885415893801 ∧
    (20*piHi*a+8*piHi*rH*col+4*s6Hi*piHi*n+4*piHi^2*Xb^2)*eW*Z^2*G ≤ 520917807630409969598365252992 ∧
    4*piHi*a*G ≤ 4829346305384748562 ∧ 4*piHi*r*G ≤ 4650793120580685029 ∧
    24*piHi^2*Z^2*(Kbar*Xb+r)^2*G ≤ 1365895908490269825862096007723320408 ∧
    4*s6Hi*piHi^2*Z*(Kbar*(3/2*a)*Xb+(2*Xb*r+r^2)*i6Hi)*G ≤ 1123338816167737424751287842 ∧
    24*piHi^2*Z^2*(5*a*i6Hi+r)^2*G ≤ 1233404706444316973833345345533274564 ∧
    4*s6Hi*piHi^2*Z*((Xb+r)^2*i6Hi)*G ≤ 848059796110598401059454341 ∧
    (20*piHi*a+4*s6Hi*piHi*r)*eW*Z^2*G ≤ 344357792615811006684717427693 := by
  decide +kernel

/-- Check a closed rational proposition from the original SC175 parameters. -/
theorem level3 :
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
    (20*piHi*a+4*s6Hi*piHi*r)*eW*Z^2*G ≤ 578330656065114046892892747616 := by
  decide +kernel

/-- Check a closed rational proposition from the original SC175 parameters. -/
theorem col0 :
  (decide ((Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((0:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((0:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ))) = true := by
  decide +kernel

/-- Check a closed rational proposition from the original SC175 parameters. -/
theorem col1 :
  (decide ((Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((0:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((0:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ))) = true := by
  decide +kernel

/-- Check a closed rational proposition from the original SC175 parameters. -/
theorem col2 :
  (decide ((Rat.abs ((3:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((1:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((3:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((1:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((3:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((1:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ))) = true := by
  decide +kernel

/-- Check a closed rational proposition from the original SC175 parameters. -/
theorem col3 :
  (decide ((Rat.abs ((3:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((1:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((3:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((1:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((3:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((3:ℚ)-2)) + (Rat.abs ((0:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ)) && decide ((Rat.abs ((1:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((1:ℚ)-2)) + (Rat.abs ((4:ℚ)-2)) ≤ (2 : ℚ)*(6:ℚ))) = true := by
  decide +kernel

#print axioms scalar_bounds
#print axioms nonnegative_bar
#print axioms level0
#print axioms level1
#print axioms level2
#print axioms level3
#print axioms col0
#print axioms col1
#print axioms col2
#print axioms col3
run_cmd do
  for decl in [``scalar_bounds, ``nonnegative_bar, ``level0, ``level1, ``level2, ``level3, ``col0, ``col1, ``col2, ``col3] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.AuditLiteral
