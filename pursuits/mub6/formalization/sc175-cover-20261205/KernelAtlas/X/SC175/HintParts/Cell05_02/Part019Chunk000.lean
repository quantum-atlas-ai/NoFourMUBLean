import KernelAtlas.X.SC175.HintParts.Cell05_02.Part018

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d6013 : List Nat := [2102149583892635654]
noncomputable def suffix6013 : List Nat := d6013 ++ suffix6014
private noncomputable def low6013 : Nat := 0x1d2c55e8aca7e006
noncomputable def p6013 : Nat := low6013 + (2^62)^1 * p6014
theorem ok6013 : unpackL 62 11530 p6013 = suffix6013 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11529)
    (lo := low6013) (hi := p6014) (front := d6013) (back := suffix6014)
    (by decide +kernel) (by decide +kernel) ok6014

private noncomputable def d5980 : List Nat := [0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123]
noncomputable def suffix5980 : List Nat := d5980 ++ suffix6013
private noncomputable def low5980 : Nat := 0x7b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000000
noncomputable def p5980 : Nat := low5980 + (2^62)^33 * p6013
theorem ok5980 : unpackL 62 11563 p5980 = suffix5980 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 11530)
    (lo := low5980) (hi := p6013) (front := d5980) (back := suffix6013)
    (by decide +kernel) (by decide +kernel) ok6013

private noncomputable def d5947 : List Nat := [0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123]
noncomputable def suffix5947 : List Nat := d5947 ++ suffix5980
private noncomputable def low5947 : Nat := 0x7b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000000
noncomputable def p5947 : Nat := low5947 + (2^62)^33 * p5980
theorem ok5947 : unpackL 62 11596 p5947 = suffix5947 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 11563)
    (lo := low5947) (hi := p5980) (front := d5947) (back := suffix5980)
    (by decide +kernel) (by decide +kernel) ok5980

private noncomputable def d5946 : List Nat := [1274138352570048518]
noncomputable def suffix5946 : List Nat := d5946 ++ suffix5947
private noncomputable def low5946 : Nat := 0x11aea614bba3a006
noncomputable def p5946 : Nat := low5946 + (2^62)^1 * p5947
theorem ok5946 : unpackL 62 11597 p5946 = suffix5946 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11596)
    (lo := low5946) (hi := p5947) (front := d5946) (back := suffix5947)
    (by decide +kernel) (by decide +kernel) ok5947

private noncomputable def d5945 : List Nat := [2129399382077349894]
noncomputable def suffix5945 : List Nat := d5945 ++ suffix5946
private noncomputable def low5945 : Nat := 0x1d8d2574b9a82006
noncomputable def p5945 : Nat := low5945 + (2^62)^1 * p5946
theorem ok5945 : unpackL 62 11598 p5945 = suffix5945 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11597)
    (lo := low5945) (hi := p5946) (front := d5945) (back := suffix5946)
    (by decide +kernel) (by decide +kernel) ok5946

private noncomputable def d5944 : List Nat := [440771455930261510]
noncomputable def suffix5944 : List Nat := d5944 ++ suffix5945
private noncomputable def low5944 : Nat := 0x61def4dc9dae006
noncomputable def p5944 : Nat := low5944 + (2^62)^1 * p5945
theorem ok5944 : unpackL 62 11599 p5944 = suffix5944 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11598)
    (lo := low5944) (hi := p5945) (front := d5944) (back := suffix5945)
    (by decide +kernel) (by decide +kernel) ok5945

private noncomputable def d5927 : List Nat := [0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123]
noncomputable def suffix5927 : List Nat := d5927 ++ suffix5944
private noncomputable def low5927 : Nat := 0x7b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000000
noncomputable def p5927 : Nat := low5927 + (2^62)^17 * p5944
theorem ok5927 : unpackL 62 11616 p5927 = suffix5927 :=
  PackedSteps.concat (w := 62) (n := 17) (m := 11599)
    (lo := low5927) (hi := p5944) (front := d5927) (back := suffix5944)
    (by decide +kernel) (by decide +kernel) ok5944

private noncomputable def d5926 : List Nat := [1561832441933668358]
noncomputable def suffix5926 : List Nat := d5926 ++ suffix5927
private noncomputable def low5926 : Nat := 0x15acbe54bc232006
noncomputable def p5926 : Nat := low5926 + (2^62)^1 * p5927
theorem ok5926 : unpackL 62 11617 p5926 = suffix5926 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11616)
    (lo := low5926) (hi := p5927) (front := d5926) (back := suffix5927)
    (by decide +kernel) (by decide +kernel) ok5927


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
