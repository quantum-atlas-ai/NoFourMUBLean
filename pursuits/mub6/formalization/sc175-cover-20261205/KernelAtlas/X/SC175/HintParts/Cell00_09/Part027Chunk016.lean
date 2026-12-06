import KernelAtlas.X.SC175.HintParts.Cell00_09.Part027Chunk008

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
open NoFourMUBs.KernelAtlas
private noncomputable def d530 : List Nat := [4602676311814979654]
noncomputable def suffix530 : List Nat := d530 ++ suffix531
private noncomputable def low530 : Nat := 0x3fdffdb835d64046
noncomputable def p530 : Nat := low530 + (2^62)^1 * p531
theorem ok530 : unpackL 62 17013 p530 = suffix530 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 17012)
    (lo := low530) (hi := p531) (front := d530) (back := suffix531)
    (by decide +kernel) (by decide +kernel) ok531

private noncomputable def d527 : List Nat := [0, 4404182289781627730, 3873092274087140298]
noncomputable def suffix527 : List Nat := d527 ++ suffix530
private noncomputable def low527 : Nat := 0x35bffce71b461bcaf47b31d532006d48000000000000000
noncomputable def p527 : Nat := low527 + (2^62)^3 * p530
theorem ok527 : unpackL 62 17016 p527 = suffix527 :=
  PackedSteps.concat (w := 62) (n := 3) (m := 17013)
    (lo := low527) (hi := p530) (front := d527) (back := suffix530)
    (by decide +kernel) (by decide +kernel) ok530

private noncomputable def d430 : List Nat := [0, 4610846436064827426, 4610793230219729138, 17, 4611206680632825914, 4610863916439296082, 4493620466363783450, 4611321415633943090, 4575239412769880850, 4611119251842561882, 4566073884201916562, 17, 4206358028255509386, 4610679551142655730, 4610617583539099586, 4529922740836112546, 4547936744359598450, 4610899719563441450, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 4611471524874966978, 4494518208279091490, 4610670643254843170, 4610573482722818042, 4611075331649034474, 4611030947641571786, 4610873236610749826, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 4611515410549037106, 0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947]
noncomputable def suffix430 : List Nat := d430 ++ suffix527
private noncomputable def low430 : Nat := 0x3b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000003fff64d54203d8320000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000003ffd1cc77c8a1582fff6b0ddca08e72bffdd4956781d8eafff0309e621ddfebffc64858b86d722f97ef1fd6400648bfff3ceb540057c20000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc000000000000000fff4d3761e1bd4abf1d845f7c801972fb7612edce00628bffc34439e0497c2fff1b27e4c0fdbcba5ffc5728483b8a0000000000000047f5df4016e0b1892fff7f21d7c29dd6bf7e84015883fb12fffad195300ce8cbe5c8c018509d91afff45135dc1f614bffe4c0b7907183a0000000000000047ffcd4038c05d8f2fff4119dfe146088000000000000000
noncomputable def p430 : Nat := low430 + (2^62)^97 * p527
theorem ok430 : unpackL 62 17113 p430 = suffix430 :=
  PackedSteps.concat (w := 62) (n := 97) (m := 17016)
    (lo := low430) (hi := p527) (front := d430) (back := suffix527)
    (by decide +kernel) (by decide +kernel) ok527

private noncomputable def d422 : List Nat := [0, 4610934645759375258, 4611110867898644090, 4610741432872048202, 4610758930426394218, 4611110833706096690, 4610899972589237450, 4611392604519855938]
noncomputable def suffix422 : List Nat := d422 ++ suffix430
private noncomputable def low422 : Nat := 0xfffbd4910113dd0bffd3518710a34cafff7d37d7c0760cbffcb4d18106766afff2939e260e592bffdf4e7550ab67afff55285ac1dde68000000000000000
noncomputable def p422 : Nat := low422 + (2^62)^8 * p430
theorem ok422 : unpackL 62 17121 p422 = suffix422 :=
  PackedSteps.concat (w := 62) (n := 8) (m := 17113)
    (lo := low422) (hi := p430) (front := d422) (back := suffix430)
    (by decide +kernel) (by decide +kernel) ok430

private noncomputable def d421 : List Nat := [0]
noncomputable def suffix421 : List Nat := d421 ++ suffix422
private noncomputable def low421 : Nat := 0x0
noncomputable def p421 : Nat := low421 + (2^62)^1 * p422
theorem ok421 : unpackL 62 17122 p421 = suffix421 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 17121)
    (lo := low421) (hi := p422) (front := d421) (back := suffix422)
    (by decide +kernel) (by decide +kernel) ok422

private noncomputable def d418 : List Nat := [0, 4610652871074133898, 4611040027957499274]
noncomputable def suffix418 : List Nat := d418 ++ suffix421
private noncomputable def low418 : Nat := 0x3ffdb4799f83958afff1516e8c08de28000000000000000
noncomputable def p418 : Nat := low418 + (2^62)^3 * p421
theorem ok418 : unpackL 62 17125 p418 = suffix418 :=
  PackedSteps.concat (w := 62) (n := 3) (m := 17122)
    (lo := low418) (hi := p421) (front := d418) (back := suffix421)
    (by decide +kernel) (by decide +kernel) ok421

private noncomputable def d417 : List Nat := [4611243218036863870]
noncomputable def suffix417 : List Nat := d417 ++ suffix418
private noncomputable def low417 : Nat := 0x3ffe6d468004337e
noncomputable def p417 : Nat := low417 + (2^62)^1 * p418
theorem ok417 : unpackL 62 17126 p417 = suffix417 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 17125)
    (lo := low417) (hi := p418) (front := d417) (back := suffix418)
    (by decide +kernel) (by decide +kernel) ok418

private noncomputable def d416 : List Nat := [0]
noncomputable def suffix416 : List Nat := d416 ++ suffix417
private noncomputable def low416 : Nat := 0x0
noncomputable def p416 : Nat := low416 + (2^62)^1 * p417
theorem ok416 : unpackL 62 17127 p416 = suffix416 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 17126)
    (lo := low416) (hi := p417) (front := d416) (back := suffix417)
    (by decide +kernel) (by decide +kernel) ok417


end NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
