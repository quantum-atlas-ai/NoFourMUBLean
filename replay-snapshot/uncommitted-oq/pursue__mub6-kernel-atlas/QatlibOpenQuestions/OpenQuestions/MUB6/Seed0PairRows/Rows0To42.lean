module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IntegerEdges
import Lean.Util.CollectAxioms

/-! Physical exclusions for consecutive actual seed-0 rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

namespace Row0

theorem physical : PhysicalRow 0 := by
  intro b hb
  exact (Nat.not_lt_zero _ hb).elim
#print axioms physical
end Row0

namespace Row1

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0520882223b37e2223b37e09]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 1 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 1 = true := by decide +kernel
private theorem tested : checkRange 0 test 1 = true :=
  part0

theorem physical : PhysicalRow 1 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 1 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 1 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row1

namespace Row2

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0563df1723b1da0123b1d9e8, 0x2513bbc065e7bf723aacee323aaceca]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 2 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 2 = true := by decide +kernel
private theorem tested : checkRange 0 test 2 = true :=
  part0

theorem physical : PhysicalRow 2 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 2 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 2 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row2

namespace Row3

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc07a7f39e239fe90f239fe8f6, 0x2513bbc0563223d23b1db3223b1db19]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 3 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 3 = true := by decide +kernel
private theorem tested : checkRange 0 test 3 = true :=
  part0

theorem physical : PhysicalRow 3 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 3 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 3 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row3

namespace Row4

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc0563223d23b1db3223b1db19, 0x2513bbc075b89cb23a2a1a123a2a188]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 4 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 4 = true := by decide +kernel
private theorem tested : checkRange 0 test 4 = true :=
  part0

theorem physical : PhysicalRow 4 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 4 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 4 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row4

namespace Row5

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc052215a123b37bbe23b37ba5, 0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc07e17f7f239dbf3c239dbf23, 0x2513bbc06ea749923a671ad23a67194, 0x2513bbc0520882223b37e2223b37e09]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 5 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 5 = true := by decide +kernel
private theorem tested : checkRange 0 test 5 = true :=
  part0

theorem physical : PhysicalRow 5 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 5 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 5 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row5

namespace Row6

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc07d3e510239e4837239e481e, 0x2513bbc0520882223b37e2223b37e09, 0x2513bbc0520882223b37e2223b37e09, 0x2513bbc0618086323acf58423acf56b, 0x2513bbc087bf7782397c1152397c0fc]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 6 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 6 = true := by decide +kernel
private theorem tested : checkRange 0 test 6 = true :=
  part0

theorem physical : PhysicalRow 6 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 6 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 6 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row6

namespace Row7

noncomputable def bounds : Array (Array Nat) := #[
  #[0x24cbb0a0696f99223a926c423a926ab, 0x24cbb0a052215a123b37bbf23b37ba6, 0x24cbb0a0563223d23b1db3223b1db19, 0x24cbb0a075b89cb23a2a1a123a2a188, 0x24cbb0a05b57c5623afaf7b23afaf62, 0x24cbb0a07a8fb2b239fe6ac239fe693, 0x24cbb0a0520882223b37e2223b37e09]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 7 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 7 = true := by decide +kernel
private theorem tested : checkRange 0 test 7 = true :=
  part0

theorem physical : PhysicalRow 7 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 7 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 7 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row7

namespace Row8

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc0650273323ab52e023ab52c7, 0x2513bbc08534071239962d4239962bb, 0x2513bbc0520882223b37e2223b37e09, 0x2513bbc07a7f39e239fe90e239fe8f5, 0x2513bbc0563223d23b1db3223b1db19, 0x2513bbc06952bab23a92a5923a92a40, 0x24cbb0a06ea749923a671ad23a67194]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 8 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 8 = true := by decide +kernel
private theorem tested : checkRange 0 test 8 = true :=
  part0

theorem physical : PhysicalRow 8 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 8 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 8 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row8

namespace Row9

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc080e6cca239c18ea239c18d1, 0x2513bbc0618086223acf58423acf56b, 0x2513bbc087bf7792397c1162397c0fd, 0x2513bbc075b89cb23a2a1a023a2a187, 0x2513bbc080e6cc9239c18e9239c18d0, 0x2513bbc0618086323acf58423acf56b, 0x2513bbc08534072239962d3239962ba, 0x24cbb0a05b57c5523afaf7b23afaf62, 0x2513bbc0520882223b37e2123b37e08]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 9 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 9 = true := by decide +kernel
private theorem tested : checkRange 0 test 9 = true :=
  part0

theorem physical : PhysicalRow 9 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 9 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 9 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row9

namespace Row10

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0520882223b37e2223b37e09, 0x2513bbc071d7d0f23a4cbc123a4cba8, 0x2513bbc06ecbec123a66ce623a66ccd, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc0563df1723b1da0123b1d9e8, 0x2513bbc04abdbc223b6349d23b63484, 0x24cbb0a0618086323acf58423acf56b, 0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc0618086323acf58423acf56b]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 10 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 10 = true := by decide +kernel
private theorem tested : checkRange 0 test 10 = true :=
  part0

theorem physical : PhysicalRow 10 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 10 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 10 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row10

namespace Row11

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc06952baf23a92a5923a92a40, 0x2513bbc0520882223b37e2223b37e09, 0x2513bbc0563df1723b1da0023b1d9e7, 0x2513bbc0696f99223a926c423a926ab, 0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc06ecbec123a66ce623a66ccd, 0x24cbb0a04abdbc223b6349d23b63484, 0x2513bbc06ecbec123a66ce623a66ccd, 0x2513bbc04abdbc423b6349d23b63484, 0x2513bbc0520882223b37e2223b37e09]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 11 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 11 = true := by decide +kernel
private theorem tested : checkRange 0 test 11 = true :=
  part0

theorem physical : PhysicalRow 11 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 11 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 11 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row11

namespace Row12

noncomputable def bounds : Array (Array Nat) := #[
  #[0x24cbb0a08f2366f2392da372392da1e, 0x24cbb0a09449009238f1965238f194c, 0x24cbb0a0578a17b23b14f8823b14f6f, 0x24cbb0a07a7f39e239fe90e239fe8f5, 0x24cbb0a07a7f39e239fe90e239fe8f5, 0x24cbb0a0a59a9c923820b8823820b6f, 0x24cbb0a0563223c23b1db3123b1db18, 0x2483a580520882223b37e2123b37e08, 0x24cbb0a09a6041e238abb31238abb18, 0x24cbb0a084e830d23996ec523996eac, 0x24cbb0a071d7d0f23a4cbc123a4cba8, 0x24cbb0a0618086323acf58423acf56b]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 12 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 12 = true := by decide +kernel
private theorem tested : checkRange 0 test 12 = true :=
  part0

theorem physical : PhysicalRow 12 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 12 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 12 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row12

namespace Row13

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc070420bc0b36dd420b36dd29, 0x2513bbc0624cd5a0b1cd9280b1cd90f, 0x2513bbc0680d5770b36dd420b36dd29, 0x2513bbc063b15e40b837a680b837a4f, 0x2513bbc0678228e0b094d020b094ce9, 0x2513bbc060dc3630b5087650b50874c, 0x2513bbc05de066c0b1dbd190b1dbd00, 0x24cbb0a062525ea0b28288e0b282875, 0x2513bbc05182dd30b5d00df0b5d00c6, 0x2513bbc050ab10e0b8232100b8231f7, 0x2513bbc0543b79b0b5087650b50874c, 0x2513bbc055b34e70b5b9ae60b5b9acd, 0x24cbb0a05bf02020b3694050b3693ec]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 13 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 13 = true := by decide +kernel
private theorem tested : checkRange 0 test 13 = true :=
  part0

theorem physical : PhysicalRow 13 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 13 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 13 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row13

namespace Row14

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0791e23b0af604c90af604b0, 0x2513bbc06e21fb30acef8740acef85b, 0x2513bbc06e258aa0b0fbcfe0b0fbce5, 0x2513bbc06ab99c90b5c72e40b5c72cb, 0x2513bbc0724694b0abb72290abb7210, 0x2513bbc06f46a120af5f26d0af5f254, 0x2513bbc064a7eeb0af69fe40af69fcb, 0x24cbb0a06ac232f0af44f310af44f18, 0x2513bbc05ee94c10b1c043a0b1c0421, 0x2513bbc05ea558c0b4151200b415107, 0x2513bbc060ebaa20b0f878c0b0f8773, 0x2513bbc062399a60b1ab5cf0b1ab5b6, 0x24cbb0a060c24430b1caef30b1caeda, 0x2513bbc06952bab23a92a5923a92a40]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 14 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 14 = true := by decide +kernel
private theorem tested : checkRange 0 test 14 = true :=
  part0

theorem physical : PhysicalRow 14 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 14 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 14 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row14

namespace Row15

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0603de0c0b27c0670b27c04e, 0x2513bbc0627e5360b160c470b160c2e, 0x2513bbc057fd3e50b41ba720b41ba59, 0x2513bbc04ebf98c0b7bb19c0b7bb183, 0x2513bbc05f00ec70b0da62c0b0da613, 0x2513bbc0588290c0b35ba450b35ba2c, 0x2513bbc056a743b0b3cbf5d0b3cbf44, 0x24cbb0a06ca42490b4f7d7c0b4f7d63, 0x2513bbc0515eec10b565bfa0b565be1, 0x2513bbc0618c9fa0b8fa94f0b8fa936, 0x2513bbc04ff5bf50b5caa6d0b5caa54, 0x2513bbc056c065a0b6830060b682fed, 0x24cbb0a05f00c930b70938a0b709371, 0x2513bbc05b57c5623afaf7b23afaf62, 0x2513bbc05b57c5623afaf7b23afaf62]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 15 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 15 = true := by decide +kernel
private theorem tested : checkRange 0 test 15 = true :=
  part0

theorem physical : PhysicalRow 15 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 15 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 15 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row15

namespace Row16

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0834b5660b642ca00b642c87, 0x2513bbc0688ba3b0b232e900b232e77, 0x2513bbc07342d3a0b642ca00b642c87, 0x2513bbc077b6d030bb724db0bb724c2, 0x2513bbc07341d6c0b2353570b23533e, 0x2513bbc072d2de90b5de1600b5de147, 0x2513bbc066007c70b4b33d40b4b33bb, 0x24cbb0a058d566f0b2e29e00b2e29c7, 0x2513bbc05f626dd0b7096620b709649, 0x2513bbc048f0e680b74e8d40b74e8bb, 0x2513bbc0608eb2d0b6a95b50b6a959c, 0x2513bbc0580cb120b62078f0b620776, 0x24cbb0a05252cc00b5087650b50874c, 0x2513bbc04abdbc423b6349d23b63484, 0x2513bbc04abdbc423b6349d23b63484, 0x2513bbc04abdbc423b6349d23b63484]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 16 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem tested : checkRange 0 test 16 = true :=
  part0

theorem physical : PhysicalRow 16 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 16 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 16 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row16

namespace Row17

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc081480be0aeaa6f40aeaa6db, 0x2513bbc070878560aa6ad000aa6ace7, 0x2513bbc070f66db0b03cf8d0b03cf74, 0x2513bbc073aee380b5765c90b5765b0, 0x2513bbc075d72c10aafa3310aafa318, 0x2513bbc075e099b0adb14db0adb14c2, 0x2513bbc069fa7210afb08800afb0867, 0x24cbb0a068f5ad30adbdd760adbdd5d, 0x2513bbc0684942e0b0762380b07621f, 0x2513bbc05ee94c00b1c04390b1c0420, 0x2513bbc0676c13c0b0dc09c0b0dc083, 0x2513bbc061e570c0b0212210b021208, 0x24cbb0a05c8f98c0b1aae6c0b1aae53, 0x2513bbc097fcdee238c64b8238c649f, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc0618086323acf58423acf56b],
  #[0x2513bbc0616ba3123acf7e823acf7cf]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 17 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 1 = true := by decide +kernel
private theorem tested : checkRange 0 test 17 = true :=
  (checked_append 0 test 16 1 part0 part16)

theorem physical : PhysicalRow 17 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 17 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 17 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row17

namespace Row18

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc088c33740a9a07b00a9a0797, 0x2513bbc078722650a5a99a60a5a998d, 0x2513bbc07b861640aa6b2d20aa6b2b9, 0x2513bbc07cb92150b1273750b12735c, 0x2513bbc07eff68a0a4c10a60a4c108d, 0x2513bbc07d5fc9a0a95250f0a9524f6, 0x2513bbc0754ca610a9d1e750a9d1e5c, 0x24cbb0a073651950a82bfe10a82bfc8, 0x2513bbc0704b1b50acdb7e60acdb7cd, 0x2513bbc068286e60ae20be10ae20bc8, 0x2513bbc0724694b0abb72290abb7210, 0x2513bbc06d6005a0aaf67670aaf674e, 0x24cbb0a06b43f3b0ab50b840ab50b6b, 0x2513bbc09824b18238c5d88238c5d6f, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc08edcfb92392e6262392e60d],
  #[0x2513bbc07a7f39e239fe90f239fe8f6, 0x2513bbc05b57c5623afaf7b23afaf62]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 18 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 2 = true := by decide +kernel
private theorem tested : checkRange 0 test 18 = true :=
  (checked_append 0 test 16 2 part0 part16)

theorem physical : PhysicalRow 18 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 18 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 18 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row18

namespace Row19

noncomputable def bounds : Array (Array Nat) := #[
  #[0x24cbb0a0a6b40780b14a48c0b14a473, 0x24cbb0a0897fd300ab820600ab82047, 0x24cbb0a0969630a0b20f1710b20f158, 0x24cbb0a09d7dd320b85993e0b859925, 0x24cbb0a0954109b0aba4f8a0aba4f71, 0x24cbb0a097e6fc20afffe920afffe79, 0x24cbb0a087159a70af491090af490f0, 0x2483a580724694b0abb72280abb720f, 0x24cbb0a0839f5080b17ff540b17ff3b, 0x24cbb0a0676c13c0b0dc09c0b0dc083, 0x24cbb0a084d2ca70b0c28cd0b0c28b4, 0x24cbb0a07b793100b02cddc0b02cdc3, 0x2483a5806e68dbc0af8640f0af863f6, 0x24cbb0a09449005238f1965238f194c, 0x24cbb0a04abdbc223b6349d23b63484, 0x24cbb0a09449005238f1965238f194c],
  #[0x24cbb0a0696f99223a926c323a926aa, 0x24cbb0a0618086323acf58423acf56b, 0x24cbb0a0520882223b37e2223b37e09]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 19 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 3 = true := by decide +kernel
private theorem tested : checkRange 0 test 19 = true :=
  (checked_append 0 test 16 3 part0 part16)

theorem physical : PhysicalRow 19 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 19 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 19 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row19

namespace Row20

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc08ac27f70a7d26340a7d261b, 0x2513bbc07ca287e0a4fa0da0a4fa0c1, 0x2513bbc08143c4f0a89fc250a89fc0c, 0x2513bbc07fe5e340af491090af490f0, 0x2513bbc082582ce0a2f58110a2f57f8, 0x2513bbc07ff5df30a89d96d0a89d954, 0x2513bbc077c5bd30a6c70ab0a6c7092, 0x24cbb0a077b5ac20a6404420a640429, 0x2513bbc070f2d870ab4f2e50ab4f2cc, 0x2513bbc06be61e70ad5a6bc0ad5a6a3, 0x2513bbc07403e280a969ff80a969fdf, 0x2513bbc0733b0410a9db8230a9db80a, 0x24cbb0a071c14900a89c51b0a89c502, 0x2513bbc08edcfb92392e6262392e60d, 0x2513bbc0616ba3123acf7e823acf7cf, 0x2513bbc0a8b26e3237f61c3237f61aa],
  #[0x2513bbc08eb28c32392ed552392ed3c, 0x2513bbc09449006238f1964238f194b, 0x2513bbc04abdbc423b6349d23b63484, 0x24cbb0a0616ba3123acf7e823acf7cf]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 20 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 4 = true := by decide +kernel
private theorem tested : checkRange 0 test 20 = true :=
  (checked_append 0 test 16 4 part0 part16)

theorem physical : PhysicalRow 20 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 20 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 20 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row20

namespace Row21

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc06d23ae00ae2678d0ae26774, 0x2513bbc070d65680ae2ff2c0ae2ff13, 0x2513bbc06b28c2b0afc7dc80afc7daf, 0x2513bbc05e0cb5c0b426de40b426dcb, 0x2513bbc06f306730abb93a50abb938c, 0x2513bbc066c8e560b02a2220b02a209, 0x2513bbc0658e0ce0ae366800ae36667, 0x24cbb0a079fb7bd0b087cc60b087cad, 0x2513bbc05bea1680b22b20a0b22b1f1, 0x2513bbc06d646480b68a3f80b68a3df, 0x2513bbc05f088120b0fa0da0b0fa0c1, 0x2513bbc069343810b2e69680b2e694f, 0x24cbb0a070c9eda0b1cd9280b1cd90f, 0x2513bbc04abdbc423b6349d23b63484, 0x2513bbc04abdbc423b6349d23b63484, 0x2513bbc0696f99323a926c323a926aa],
  #[0x2513bbc06952bab23a92a5923a92a40, 0x2513bbc08f153502392dc9c2392dc83, 0x2513bbc07a7f39e239fe90f239fe8f6, 0x24cbb0a080e6cc9239c18e9239c18d0, 0x2513bbc0618086323acf58423acf56b]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 21 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 5 = true := by decide +kernel
private theorem tested : checkRange 0 test 21 = true :=
  (checked_append 0 test 16 5 part0 part16)

theorem physical : PhysicalRow 21 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 21 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 21 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row21

namespace Row22

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc07cdbdee0ad136880ad1366f, 0x2513bbc06eb64730aa2e3f20aa2e3d9, 0x2513bbc07186b610ad136880ad1366f, 0x2513bbc070420bc0b36dd420b36dd29, 0x2513bbc07403e280a969ffa0a969fe1, 0x2513bbc06f6b36f0ae347fe0ae347e5, 0x2513bbc06ca67890acb34f10acb34d8, 0x24cbb0a06ea2cde0ac1c1330ac1c11a, 0x2513bbc0646205e0b0951ac0b095193, 0x2513bbc0603de0b0b27c0650b27c04c, 0x2513bbc0662a8480afd244b0afd2432, 0x2513bbc062cf8b30af47cbf0af47ca6, 0x24cbb0a066a38110ae366800ae36667, 0x2513bbc05b7931f23afabe623afabcd, 0x2513bbc05b7931f23afabe623afabcd, 0x2513bbc0696f99223a926c423a926ab],
  #[0x2513bbc05b57c5523afaf7b23afaf62, 0x2513bbc06ea749923a671ad23a67194, 0x2513bbc0520882223b37e2223b37e09, 0x24cbb0a075b89cb23a2a1a123a2a188, 0x2513bbc0618086323acf58423acf56b, 0x2513bbc05b57c5523afaf7b23afaf62]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 22 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 6 = true := by decide +kernel
private theorem tested : checkRange 0 test 22 = true :=
  (checked_append 0 test 16 6 part0 part16)

theorem physical : PhysicalRow 22 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 22 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 22 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row22

namespace Row23

noncomputable def bounds : Array (Array Nat) := #[
  #[0x23e801107250be20a8f7e4e0a8f7e35, 0x23e8011078a34030a817e630a817e4a, 0x23e801106d2ac880ab66b320ab66b19, 0x23e8011062d78020b02ccd50b02ccbc, 0x23e801107491ef40a6f37cc0a6f37b3, 0x23e801106e470ce0aa6627c0aa66263, 0x23e801106e145320ab4b18f0ab4b176, 0x239ff5f083f85ce0acb93390acb9320, 0x23e8011069b75670ada83f70ada83de, 0x23e801107aa7ab00b2475fd0b2475e4, 0x23e8011069b3af90ada3e3c0ada3e23, 0x23e8011070ba2100ae936530ae9363a, 0x239ff5f077971a80afbaf660afbaf4d, 0x23e80110850670223996a02239969e9, 0x23e8011052215a123b37bbe23b37ba5, 0x23e80110618086223acf58423acf56b],
  #[0x23e801107a8fb2b239fe6ad239fe694, 0x23e80110563223d23b1db3223b1db19, 0x23e80110563223d23b1db3223b1db19, 0x239ff5f07a7f39e239fe90e239fe8f5, 0x23e8011071d7d0f23a4cbc123a4cba8, 0x23e80110618086223acf58423acf56b, 0x23e80110520882223b37e2223b37e09]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 23 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 7 = true := by decide +kernel
private theorem tested : checkRange 0 test 23 = true :=
  (checked_append 0 test 16 7 part0 part16)

theorem physical : PhysicalRow 23 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 23 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 23 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row23

namespace Row24

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc242f8429132063e2132063c9, 0x2513bbc23149396127616af12761696, 0x2513bbc25012903139f62e6139f62cd, 0x2513bbc2571c93514327d0d14327cf4, 0x2513bbc243766c912f9a9a312f9a98a, 0x2513bbc233195a412a9b3dc12a9b3c3, 0x2513bbc2640195b1487107114871058, 0x24cbb0a2557912113d7ab5a13d7ab41, 0x2513bbc24bbef1b13cdce2513cdce0c, 0x2513bbc24bbd08713dd4fd413dd4fbb, 0x2513bbc259e35c41434483b14344822, 0x2513bbc24b24b51138915a71389158e, 0x24cbb0a26df795e14f35e3314f35e1a, 0x2513bbc0ef9c5960b16d2df0b16d2c6, 0x2513bbc1073bac10bbd64300bbd6417, 0x2513bbc10a9f4350be51f080be51eef],
  #[0x2513bbc0f6948a90b17c2290b17c210, 0x2513bbc115736310c42077c0c420763, 0x2513bbc10900a030c26328d0c263274, 0x24cbb0a0fe8e9f60b4bb5c50b4bb5ac, 0x2513bbc0fc105c70baa644b0baa6432, 0x2513bbc102d4f6a0bc30bbe0bc30ba5, 0x2513bbc0fa99c6c0bca08620bca0849, 0x23e80111169d2220c9ff9880c9ff96f]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 24 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 8 = true := by decide +kernel
private theorem tested : checkRange 0 test 24 = true :=
  (checked_append 0 test 16 8 part0 part16)

theorem physical : PhysicalRow 24 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 24 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 24 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row24

namespace Row25

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc255734e713d70bdc13d70bc3, 0x2513bbc24561cd5132ad4f6132ad4dd, 0x2513bbc263abe221453bc631453bc4a, 0x2513bbc2690e32114ef864d14ef8634, 0x2513bbc256208a513a9c90a13a9c8f1, 0x2513bbc247421271364bbda1364bbc1, 0x2513bbc272bdaf6153483481534832f, 0x24cbb0a265c62c814840ee414840ecb, 0x2513bbc25be69c4148725a51487258c, 0x2513bbc25cd945f149597571495973e, 0x2513bbc26965f6214e7a6c214e7a6a9, 0x2513bbc25e3f557143eca42143eca29, 0x24cbb0a27d7d51d159fd432159fd419, 0x2513bbc0e5bdb430a2f203a0a2f2021, 0x2513bbc0fb6a3f20ad6716f0ad67156, 0x2513bbc1002fff70afd5c790afd5c60],
  #[0x2513bbc0ea2fb1e0a2b4d430a2b4d2a, 0x2513bbc1092c6710b5c72e40b5c72cb, 0x2513bbc0fe8e9f60b4bb5c50b4bb5ac, 0x24cbb0a0efea3b00a64a18a0a64a171, 0x2513bbc0f1b03da0acf47380acf471f, 0x2513bbc0f966ee70ae0fdd60ae0fdbd, 0x2513bbc0f1be8300aee04670aee044e, 0x23e801110d6a1e10bc3ec240bc3ec0b, 0x2513bbc0520882223b37e2223b37e09]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 25 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 9 = true := by decide +kernel
private theorem tested : checkRange 0 test 25 = true :=
  (checked_append 0 test 16 9 part0 part16)

theorem physical : PhysicalRow 25 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 25 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 25 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row25

namespace Row26

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc234433f31262439b12624382, 0x2513bbc221e1ca211b829e211b829c9, 0x2513bbc2443217812e301e712e301ce, 0x2513bbc24bbdaf91381f2b91381f2a0, 0x2513bbc2344c812123450c0123450a7, 0x2513bbc224433de11f1965e11f19645, 0x2513bbc256fed6e13c7816213c78149, 0x24cbb0a2476626f1317cf5e1317cf45, 0x2513bbc23d5c795131aa418131aa3ff, 0x2513bbc23e53a73132e2a5e132e2a45, 0x2513bbc24c40c871379d68e1379d675, 0x2513bbc23e4f18812d0dbc412d0dbab, 0x24cbb0a2636e00e14385e0014385de7, 0x2513bbc0e0868c70a41f7040a41f6eb, 0x2513bbc0f5c18fe0ad588fe0ad588e5, 0x2513bbc0f8b65ba0af279140af278fb],
  #[0x2513bbc0e37df4e0a24c5810a24c568, 0x2513bbc102808720b43d3e20b43d3c9, 0x2513bbc0f71a7730b440db50b440d9c, 0x24cbb0a0eb67b250a5d7fa80a5d7f8f, 0x2513bbc0ec313f60ae0fdd60ae0fdbd, 0x2513bbc0f4657880af655fe0af655e5, 0x2513bbc0e993f570aee5a250aee5a0c, 0x23e80111065250c0bbdfa960bbdfa7d, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc04abdbc223b6349d23b63484]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 26 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 10 = true := by decide +kernel
private theorem tested : checkRange 0 test 26 = true :=
  (checked_append 0 test 16 10 part0 part16)

theorem physical : PhysicalRow 26 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 26 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 26 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row26

namespace Row27

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc21ed6b3811a9879611a9877d, 0x2513bbc20ad9de11102407e11024065, 0x2513bbc22dac753122d4317122d42fe, 0x2513bbc2368489112c2e9c712c2e9ae, 0x2513bbc21ecc4541182242211822409, 0x2513bbc20d0aa871135794111357928, 0x2513bbc245236f5131666331316661a, 0x24cbb0a233facbf12686bc612686bad, 0x2513bbc229d7390125e6863125e684a, 0x2513bbc229bdc38127395da127395c1, 0x2513bbc2397bc5e12c334c512c334ac, 0x2513bbc2280b46c12199b5612199b3d, 0x24cbb0a250ae72c1388c2b01388c297, 0x2513bbc0e73a5090b2159f90b2159e0, 0x2513bbc0fe980560bb772970bb7727e, 0x2513bbc1007d4f50bd2c0cd0bd2c0b4],
  #[0x2513bbc0ed093490b0c4d760b0c4d5d, 0x2513bbc10c28ef50c25da430c25da2a, 0x2513bbc0fe893420c1a4b990c1a4b80, 0x24cbb0a0f71a7730b440db50b440d9c, 0x2513bbc0f3291150bb72adb0bb72ac2, 0x2513bbc0fa9ab990bd06b6c0bd06b53, 0x2513bbc0ef55b970bc3ec240bc3ec0b, 0x23e801110c9ef9b0c939ffb0c939fe2, 0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc0850670223996a02239969e9, 0x2513bbc0520882223b37e2223b37e09]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 27 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 11 = true := by decide +kernel
private theorem tested : checkRange 0 test 27 = true :=
  (checked_append 0 test 16 11 part0 part16)

theorem physical : PhysicalRow 27 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 27 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 27 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row27

namespace Row28

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0d60ae680af104c40af104ab, 0x2513bbc0caed6620a53ff4a0a53ff31, 0x2513bbc0c6add090b11506b0b115052, 0x2513bbc0e115e920b7a58dd0b7a58c4, 0x2513bbc0c5c0fb90a8794920a879479, 0x2513bbc0da192a60abbe3650abbe34c, 0x2513bbc0cdd8f900ac0cb050ac0caec, 0x24cbb0a0c0d55780a25d0c10a25d0a8, 0x2513bbc0e007e610ab57e4d0ab57e34, 0x2513bbc0da9866c0a7e1cc50a7e1cac, 0x2513bbc0d6087780ab6a9fd0ab6a9e4, 0x2513bbc0cdd670e0aada6a50aada68c, 0x24cbb0a0bf7ec170aa12f1e0aa12f05, 0x2513bbc278e9e1a16fdd96316fdd94a, 0x2513bbc278d13ca174d7370174d7357, 0x2513bbc263631571607868e16078675],
  #[0x2513bbc270c096b16a24e0216a24de9, 0x2513bbc2678cec1167862e5167862cc, 0x2513bbc276804a71793037b17930362, 0x24cbb0a2829e6d017fb8e3317fb8e1a, 0x2513bbc2850284e189a81ef189a81d6, 0x2513bbc27f3241e17ac857917ac8560, 0x2513bbc273ec7ab1736136f17361356, 0x23e801127064992171fcb8c171fcb73, 0x2513bbc00c65f7f0063d9d50063d9bc, 0x2513bbc013d407e00b0b5f400b0b5db, 0x2513bbc018ca82900c7983f00c79826, 0x2513bbc035a406c01aa24d301aa24ba]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 28 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 12 = true := by decide +kernel
private theorem tested : checkRange 0 test 28 = true :=
  (checked_append 0 test 16 12 part0 part16)

theorem physical : PhysicalRow 28 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 28 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 28 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row28

namespace Row29

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0e80130f0bd9838d0bd98374, 0x2513bbc0d8103480b24cc640b24cc4b, 0x2513bbc0d4391340be3c6f80be3c6df, 0x2513bbc0f20b7910c6289800c628967, 0x2513bbc0d5baf710b65527f0b655266, 0x2513bbc0e9c711a0b98901a0b989001, 0x2513bbc0dff8b530bb3ccf40bb3ccdb, 0x24cbb0a0ce51b650b00c8800b00c867, 0x2513bbc0f26195e0ba6f5340ba6f51b, 0x2513bbc0e6b2d130b5365f80b5365df, 0x2513bbc0e84c5c00ba93b640ba93b4b, 0x2513bbc0d976ffa0b7d00090b7cfff0, 0x24cbb0a0cc838bb0b7cdf190b7cdf00, 0x2513bbc26ce52c2167ccb29167ccb10, 0x2513bbc26d666e616cad3a516cad38c, 0x2513bbc255e3f751580679915806780],
  #[0x2513bbc2653b0ec162a53b7162a539e, 0x2513bbc25a888f615feebb215feeb99, 0x2513bbc268d0524171ce9f8171ce9df, 0x24cbb0a2796c4ff17888e9617888e7d, 0x2513bbc2797b9a9181da9b2181da999, 0x2513bbc2737efa417202b8d17202b74, 0x2513bbc265b878116be0f7516be0f5c, 0x23e8011262591c116988af816988adf, 0x2513bbc02586ba5012a8e1d012a8e04, 0x2513bbc043ff936021772980217727f, 0x2513bbc019972a800c7983e00c79825, 0x2513bbc0094c1c10063d9d50063d9bc, 0x2513bbc0563df1723b1da0123b1d9e8]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 29 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 13 = true := by decide +kernel
private theorem tested : checkRange 0 test 29 = true :=
  (checked_append 0 test 16 13 part0 part16)

theorem physical : PhysicalRow 29 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 29 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 29 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row29

namespace Row30

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0d85c9130afc8be20afc8bc9, 0x2513bbc0c595fdc0a4582960a45827d, 0x2513bbc0c5f6fa80b06b5290b06b510, 0x2513bbc0df334b20b657be90b657bd0, 0x2513bbc0c8652560a9a75840a9a756b, 0x2513bbc0d5959ab0ab575730ab5755a, 0x2513bbc0d30c2fb0ac4c5300ac4c517, 0x24cbb0a0bdfb7f40a0f31c50a0f31ac, 0x2513bbc0dcdf03b0a9fe6870a9fe66e, 0x2513bbc0cf8a0ec0a4751750a47515c, 0x2513bbc0d6845450ab3ab780ab3ab5f, 0x2513bbc0c6497530a9022240a90220b, 0x24cbb0a0be57d8e0a8539c90a8539b0, 0x2513bbc27e526da17530fa217530f89, 0x2513bbc27e3cb3e178bb4b5178bb49c, 0x2513bbc26a0b9ce164d4219164d4200],
  #[0x2513bbc2754730b16ef6f9916ef6f80, 0x2513bbc26dddb4a16b4cddf16b4cdc6, 0x2513bbc27e2e23a17d5e7c017d5e7a7, 0x24cbb0a2860f69e1839ca931839ca7a, 0x2513bbc28b629cc18e15d0a18e15cf1, 0x2513bbc2856d21a17f346fe17f346e5, 0x2513bbc27bad90f1788807d17888064, 0x23e8011278c8cd7175e5e65175e5e4c, 0x2513bbc022889db012c205b012c2042, 0x2513bbc00819d1a005713fc005713e3, 0x2513bbc03167a6c018b8291018b8278, 0x2513bbc04d0903702727e8702727e6e, 0x2513bbc052215a323b37bbe23b37ba5, 0x2513bbc07e17f80239dbf3b239dbf22]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 30 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 14 = true := by decide +kernel
private theorem tested : checkRange 0 test 30 = true :=
  (checked_append 0 test 16 14 part0 part16)

theorem physical : PhysicalRow 30 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 30 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 30 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row30

namespace Row31

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0d65791f0b62873c0b628723, 0x2513bbc0cbed67f0acabb6f0acabb56, 0x2513bbc0c4f72e90b788f280b788f0f, 0x2513bbc0e0b8aea0be6b2690be6b250, 0x2513bbc0c53dc5a0b0623180b0622ff, 0x2513bbc0db270110b3f8f030b3f8eea, 0x2513bbc0cdda36c0b326ca30b326c8a, 0x24cbb0a0c158edf0a9c2a7b0a9c2a62, 0x2513bbc0e228aa80b30d03c0b30d023, 0x2513bbc0dc769e20afe8d320afe8d19, 0x2513bbc0d6c3f930b3a475c0b3a4743, 0x2513bbc0cd7534e0b2bda2b0b2bda12, 0x24cbb0a0be230580b1383f10b1383d8, 0x2513bbc26cd322c16885ec416885eab, 0x2513bbc26c916f916c1ec0316c1ebea, 0x2513bbc254b6b9e1587c3bf1587c3a6],
  #[0x2513bbc263b711c1622df771622df5e, 0x2513bbc2591c83f15ecad3915ecad20, 0x2513bbc2697a372170634da170634c1, 0x24cbb0a27887cdf176fe862176fe849, 0x2513bbc27abbb4218129503181294ea, 0x2513bbc273c4f4c172b53e7172b53ce, 0x2513bbc266713de16bb212416bb210b, 0x23e8011262b0f2f169a2146169a212d, 0x2513bbc006e6eb8004a369f004a3686, 0x2513bbc01a17d4f00ce489d00ce4884, 0x2513bbc0118e81c008a25c2008a25a9, 0x2513bbc02fda74c0181b3360181b31d, 0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc0563223d23b1db3223b1db19, 0x2513bbc0616ba3123acf7e823acf7cf]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 31 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 15 = true := by decide +kernel
private theorem tested : checkRange 0 test 31 = true :=
  (checked_append 0 test 16 15 part0 part16)

theorem physical : PhysicalRow 31 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 31 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 31 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row31

namespace Row32

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0d2ac3430acdcdfd0acdcde4, 0x2513bbc0bd8b3a50a064d960a064d7d, 0x2513bbc0c078a020ae0b5ab0ae0b592, 0x2513bbc0d786fc00b385cd50b385cbc, 0x2513bbc0c44b0510a72b5f90a72b5e0, 0x2513bbc0cc9b2830a70830a0a7082f1, 0x2513bbc0d04c1540ab5292a0ab52911, 0x24cbb0a0b8cca9a09ee701509ee6ffc, 0x2513bbc0d4cd9450a6aa0780a6aa05f, 0x2513bbc0c5f13fa0a0a34fe0a0a34e5, 0x2513bbc0d0df9170a90eced0a90ecd4, 0x2513bbc0be1d26d0a5c08c50a5c08ac, 0x24cbb0a0ba04b3b0a77a8920a77a879, 0x2513bbc26d3940316221fd816221fbf, 0x2513bbc26dbd07f167130d0167130b7, 0x2513bbc254484e61527073015270717],
  #[0x2513bbc2623841f15c87d3c15c87d23, 0x2513bbc2597803715a38d5715a38d3e, 0x2513bbc26eec26e16c6736d16c67354, 0x24cbb0a27882011172afb9a172afb81, 0x2513bbc2813f61b17cee44017cee427, 0x2513bbc2770c85216cf386016cf3847, 0x2513bbc26b5ca581668b61b1668b602, 0x23e80112678880c164b2529164b2510, 0x2513bbc0143545d00d63ef500d63edc, 0x2513bbc023da6d101284c0c01284bf3, 0x2513bbc0110abdb00bab85e00bab845, 0x2513bbc0281c108017785e8017785cf, 0x2513bbc0563223c23b1db3123b1db18, 0x2513bbc071b431a23a4d08723a4d06e, 0x2513bbc052215a123b37bbe23b37ba5, 0x2513bbc0650273423ab52e023ab52c7]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 32 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem tested : checkRange 0 test 32 = true :=
  (checked_append 0 test 16 16 part0 part16)

theorem physical : PhysicalRow 32 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 32 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 32 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row32

namespace Row33

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0e983aa60b2f20090b2f1ff0, 0x2513bbc0d3ded370a5f31510a5f3138, 0x2513bbc0d786fc00b385cd50b385cbc, 0x2513bbc0f20e5b20ba6e0ce0ba6e0b5, 0x2513bbc0d8726ab0ac2fa9a0ac2fa81, 0x2513bbc0e5615b30ada03e80ada03cf, 0x2513bbc0e42dd6e0b047e4f0b047e36, 0x24cbb0a0ccdf5e60a3658a20a365889, 0x2513bbc0ed8adb10ad4807d0ad48064, 0x2513bbc0dd3fb130a69ec670a69ec4e, 0x2513bbc0e7b429e0aee38e30aee38ca, 0x2513bbc0d5959ab0ab575730ab5755a, 0x24cbb0a0cef47fe0abf28200abf2807, 0x2513bbc282b21a91763065217630639, 0x2513bbc282eb4ad17b1ef4d17b1ef34, 0x2513bbc27021854166b144c166b1433],
  #[0x2513bbc27b5001e171247b51712479c, 0x2513bbc2740156316ee192716ee190e, 0x2513bbc2815c60c180a644e180a6435, 0x24cbb0a28a82fc7187090e2187090c9, 0x2513bbc28d317ac190694931906947a, 0x2513bbc288b89981805cb371805cb1e, 0x2513bbc27f3241e17ac857917ac8560, 0x23e801127c99a0917887e7717887e5e, 0x2513bbc00c8131c0063d9d50063d9bc, 0x2513bbc029ef4b2014d50ee014d50d5, 0x2513bbc0000003e0000000d00000000, 0x2513bbc01d644d500ed475100ed4738, 0x2513bbc05b57c5523afaf7b23afaf62, 0x2513bbc064da1f523ab57a823ab578f, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc075b89cb23a2a1a123a2a188],
  #[0x2513bbc0563223d23b1db3223b1db19]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 33 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 1 = true := by decide +kernel
private theorem tested : checkRange 0 test 33 = true :=
  (checked_append 0 test 16 17 part0 (checked_append 16 test 16 1 part16 part32))

theorem physical : PhysicalRow 33 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 33 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 33 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row33

namespace Row34

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0e7fbf390b1800ab0b180092, 0x2513bbc0d22548a0a3fbe160a3fbdfd, 0x2513bbc0d6ffdf00b2983510b298338, 0x2513bbc0f182c820b9d21500b9d2137, 0x2513bbc0d716bcb0aac463b0aac4622, 0x2513bbc0e3938b50aba76cd0aba76b4, 0x2513bbc0e39b8a40b04831f0b048306, 0x24cbb0a0cc4602c0a2dbf660a2dbf4d, 0x2513bbc0ec6d5860ac5f9c50ac5f9ac, 0x2513bbc0dcbda5d0a5bd7400a5bd727, 0x2513bbc0e6e4ee80ae704810ae70468, 0x2513bbc0d4ead7b0aa47cc80aa47caf, 0x24cbb0a0cf08d610ac6ef2a0ac6ef11, 0x2513bbc2777e1511683094f16830936, 0x2513bbc27885e5a16e82d7616e82d5d, 0x2513bbc26230e33159792431597922a],
  #[0x2513bbc26fd5c60163d9e25163d9e0c, 0x2513bbc2676b52f162ef59a162ef581, 0x2513bbc276daad9174957731749575a, 0x24cbb0a282eb4ad17b1ef4d17b1ef34, 0x2513bbc285e8aac183f754b183f7532, 0x2513bbc27eca1ff17308c1c17308c03, 0x2513bbc273d99c616dba93316dba91a, 0x23e801127098b6616c4d01d16c4d004, 0x2513bbc033c892401a1914c01a19133, 0x2513bbc0518165c02917103029170ea, 0x2513bbc029ef4b2014d50ee014d50d5, 0x2513bbc00c8131c0063d9d50063d9bc, 0x2513bbc075b89cd23a2a1a123a2a188, 0x2513bbc0650273223ab52e023ab52c7, 0x2513bbc08f2366d2392da372392da1e, 0x2513bbc08b12b33239593c7239593ae],
  #[0x2513bbc0650273323ab52e023ab52c7, 0x2513bbc04abdbc223b6349d23b63484]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 34 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 2 = true := by decide +kernel
private theorem tested : checkRange 0 test 34 = true :=
  (checked_append 0 test 16 18 part0 (checked_append 16 test 16 2 part16 part32))

theorem physical : PhysicalRow 34 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 34 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 34 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row34

namespace Row35

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0d4cca190bce9e720bce9e59, 0x2513bbc0c5fc8370b22a8330b22a81a, 0x2513bbc0bf8176e0bd928ce0bd928b5, 0x2513bbc0dc572a00c4dc48b0c4dc472, 0x2513bbc0c38aa170b6c026a0b6c0251, 0x2513bbc0d66b7b80b9253220b925309, 0x2513bbc0cde90ff0bb772970bb7727e, 0x24cbb0a0bcaaed60b0c2d280b0c2d0f, 0x2513bbc0df6fea90b9fa1ff0b9fa1e6, 0x2513bbc0d4f254d0b563adf0b563ac6, 0x2513bbc0d52c6040bad68f60bad68dd, 0x2513bbc0c5bf0dd0b7f49c30b7f49aa, 0x24cbb0a0b8c957d0b8645f90b8645e0, 0x2513bbc2517ed391540277a15402761, 0x2513bbc251ec84615838d1915838d00, 0x2513bbc2345d6b2143d7edb143d7ec2],
  #[0x2513bbc2469246114e35fb914e35fa0, 0x2513bbc239e8b0b14b2f8c514b2f8ac, 0x2513bbc24eba48815d610ea15d610d1, 0x24cbb0a26166d51163def49163def30, 0x2513bbc265a21d516dfd2ff16dfd2e6, 0x2513bbc25b1e93e15e4563015e45617, 0x2513bbc24a8b733157ff5b5157ff59c, 0x23e801124622b9f15585e9715585e7e, 0x2513bbc02e09535018cad8c018cad73, 0x2513bbc046631d90237eff60237efdd, 0x2513bbc01e930040114dbd20114dbb9, 0x2513bbc0170e452010e5ade010e5ac5, 0x2513bbc07e17f83239dbf3d239dbf24, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc099c374c238ad7ea238ad7d1, 0x2513bbc0578a17c23b14f8823b14f6f],
  #[0x2513bbc07a3cf7a239ff2a0239ff287, 0x2513bbc09aac640238a4477238a445e, 0x2513bbc092112ba2390b6c02390b6a7]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 35 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 3 = true := by decide +kernel
private theorem tested : checkRange 0 test 35 = true :=
  (checked_append 0 test 16 19 part0 (checked_append 16 test 16 3 part16 part32))

theorem physical : PhysicalRow 35 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 35 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 35 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row35

namespace Row36

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0e49a63c0bb23d570bb23d3e, 0x2513bbc0cdfabd20ae00f470ae00f2e, 0x2513bbc0cfa58630bb23d570bb23d3e, 0x2513bbc0e9d4d470c1fce9f0c1fce86, 0x2513bbc0d44cb2d0b5347320b534719, 0x2513bbc0dece4b70b5ba6740b5ba65b, 0x2513bbc0e13f5630b9c2d470b9c2d2e, 0x24cbb0a0c8993bb0acaddb80acadd9f, 0x2513bbc0e8db1950b5f029e0b5f0285, 0x2513bbc0d6aa46e0af152a00af15287, 0x2513bbc0e353fee0b85993e0b859925, 0x2513bbc0cd58fdc0b3a609b0b3a6082, 0x24cbb0a0c8b560f0b526b1a0b526b01, 0x2513bbc266a58ae15e0a05215e0a039, 0x2513bbc26750dd91623ddf21623ddd9, 0x2513bbc24d12c2014dc70f414dc70db],
  #[0x2513bbc25c65cd71589a8611589a848, 0x2513bbc2526d516155d6fc9155d6fb0, 0x2513bbc2662915d168133d9168133c0, 0x24cbb0a273db6f416e8f3f616e8f3dd, 0x2513bbc27982d1e17858c7517858c5c, 0x2513bbc26ff1914167eaefc167eaee3, 0x2513bbc2627800c162ac19b162ac182, 0x23e801125edb4d715fc6a1115fc69f8, 0x2513bbc0302d17f01a2f7aa01a2f791, 0x2513bbc047845b90244af610244af48, 0x2513bbc020d35fa0133a7a40133a78b, 0x2513bbc0194e07601284c0d01284bf4, 0x2513bbc07a7f3a0239fe90f239fe8f6, 0x2513bbc0578a17b23b14f8823b14f6f, 0x2513bbc075b89cd23a2a1a123a2a188, 0x2513bbc0618086223acf58423acf56b],
  #[0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc0618086223acf58423acf56b, 0x2513bbc0616ba3123acf7e823acf7cf, 0x2513bbc0563223d23b1db3123b1db18]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 36 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 4 = true := by decide +kernel
private theorem tested : checkRange 0 test 36 = true :=
  (checked_append 0 test 16 20 part0 (checked_append 16 test 16 4 part16 part32))

theorem physical : PhysicalRow 36 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 36 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 36 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row36

namespace Row37

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0d58c4f60b124a130b1249fa, 0x2513bbc0c74881e0a61c9e70a61c9ce, 0x2513bbc0c4856f50b30cedc0b30cec3, 0x2513bbc0df6fea90b9fa1ff0b9fa1e6, 0x2513bbc0c509ee00aaf8a480aaf8a2f, 0x2513bbc0d709cde0ad1417a0ad14161, 0x2513bbc0cf05d3a0afdeacd0afdeab4, 0x24cbb0a0bec784b0a4e8af80a4e8adf, 0x2513bbc0deb88960ad9e0310ad9e018, 0x2513bbc0d66abb00a97c3e40a97c3cb, 0x2513bbc0d5af4970aedbd300aedbd17, 0x2513bbc0c9a33a80acb3d9d0acb3d84, 0x24cbb0a0bd89fa60adbab3f0adbab26, 0x2513bbc264bcf2815cf5dda15cf5dc1, 0x2513bbc2653b0ed162a53b6162a539d, 0x2513bbc24ae3e4b14df125a14df1241],
  #[0x2513bbc25b2721a157be90f157be8f6, 0x2513bbc2503d95b1562544f15625436, 0x2513bbc262e3a27167d7bb9167d7ba0, 0x24cbb0a2727b01c16e693ce16e693b5, 0x2513bbc2765959917801c6c17801c53, 0x2513bbc26d2ef031681800f16817ff6, 0x2513bbc25f54fc41618c2801618c267, 0x23e801125b1fef316067ee016067ec7, 0x2513bbc0254cfb4012b1ff0012b1fd7, 0x2513bbc041eefc50213c7cf0213c7b6, 0x2513bbc019885c000ca222d00ca2214, 0x2513bbc007e2deb0056eb130056eafa, 0x2513bbc0563223c23b1db3223b1db19, 0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc0888c0242397376c23973753, 0x2513bbc0563223d23b1db3123b1db18],
  #[0x2513bbc0563223d23b1db3223b1db19, 0x2513bbc071b431a23a4d08723a4d06e, 0x2513bbc0563223d23b1db3223b1db19, 0x2513bbc0520882223b37e2223b37e09, 0x2513bbc0578a17c23b14f8823b14f6f]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 37 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 5 = true := by decide +kernel
private theorem tested : checkRange 0 test 37 = true :=
  (checked_append 0 test 16 21 part0 (checked_append 16 test 16 5 part16 part32))

theorem physical : PhysicalRow 37 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 37 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 37 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row37

namespace Row38

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0e8028d90bee7bcd0bee7bb4, 0x2513bbc0d59fd570b294f3e0b294f25, 0x2513bbc0d354f1c0bf82b1f0bf82b06, 0x2513bbc0f0f79fe0c7d21ec0c7d21d3, 0x2513bbc0d5c89670b817a460b817a2d, 0x2513bbc0e7930d40ba40c300ba40c17, 0x2513bbc0e12e4860be539550be5393c, 0x24cbb0a0cd1e7370b211f240b211f0b, 0x2513bbc0f150d0e0bc264aa0bc26491, 0x2513bbc0e3510350b67b9ab0b67b992, 0x2513bbc0e810fd60bd5fc1b0bd5fc02, 0x2513bbc0d66b7b80b9253220b925309, 0x24cbb0a0cb5abbd0bae63620bae6349, 0x2513bbc255cc79e1546629c15466283, 0x2513bbc256db6f2159fa4cf159fa4b6, 0x2513bbc23abf33c1451162214511609],
  #[0x2513bbc24cc78bd14fc09ea14fc09d1, 0x2513bbc24093e6114e1c11c14e1c103, 0x2513bbc252751f3160058331600581a, 0x24cbb0a2663c56f166a51ac166a5193, 0x2513bbc267c4c0616fafb7016fafb57, 0x2513bbc25e69de315ed178015ed1767, 0x2513bbc24e74bcf1599ee6e1599ee55, 0x23e801124a68e1b15785e8615785e6d, 0x2513bbc0568eae902b6ceb502b6ce9c, 0x2513bbc07331c0f0398c67c0398c663, 0x2513bbc04b5022102535e5d02535e44, 0x2513bbc02f2425901840aeb01840ad2, 0x2513bbc09a6041f238abb31238abb18, 0x2513bbc0563223c23b1db3223b1db19, 0x2513bbc0bece1e3236be233236be21a, 0x2513bbc087bf7792397c1162397c0fd],
  #[0x2513bbc09449009238f1965238f194c, 0x2513bbc099c374c238ad7ea238ad7d1, 0x2513bbc071906ea23a4d55123a4d538, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc0618086323acf58423acf56b, 0x2513bbc0563df1723b1da0123b1d9e8]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 38 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 6 = true := by decide +kernel
private theorem tested : checkRange 0 test 38 = true :=
  (checked_append 0 test 16 22 part0 (checked_append 16 test 16 6 part16 part32))

theorem physical : PhysicalRow 38 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 38 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 38 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row38

namespace Row39

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc01c5bce3013eb068013eb04f, 0x2513bbc02d40a3d0208142b02081412, 0x2513bbc03595e530222fe5a0222fe41, 0x2513bbc03a92add0204ae8b0204ae72, 0x2513bbc027d874301bdde5d01bdde44, 0x2513bbc028ed5ba01c8dd1e01c8dd05, 0x2513bbc02157ab4012698540126983b, 0x24cbb0a02b6d19a01b5df4c01b5df33, 0x2513bbc022d54ba013960d6013960bd, 0x2513bbc03f3b34a023879380238791f, 0x2513bbc024383c1014baa7e014baa65, 0x2513bbc03c91002025cd9ca025cd9b1, 0x24cbb0a0462c2bb025c1320025c1307, 0x2513bbc0a10699f054137f0054137d7, 0x2513bbc0ce9d29b06cccece06ccceb5, 0x2513bbc0ad9c52705b00e3b05b00e22],
  #[0x2513bbc0aae7ca7059ae247059ae22e, 0x2513bbc0d5414f7071e2734071e271b, 0x2513bbc0e9ccd3907de95c707de95ae, 0x24cbb0a0e1bcc3a077573f3077573da, 0x2513bbc0ea5f21507dccb0507dccaec, 0x2513bbc0c41ba430670a7830670a76a, 0x2513bbc0c9cc48506bcbfd906bcbfc0, 0x23e80110e19f00c07894ec207894ea9, 0x2513bbc134b5b540d54cb600d54cb47, 0x2513bbc143afdef0e3f53d10e3f53b8, 0x2513bbc14254e180e2b9c0b0e2b9bf2, 0x2513bbc132b6f1d0d366bcf0d366bb6, 0x2513bbc26a9ac5b1580acb91580aca0, 0x2513bbc2724898a16254f3a16254f21, 0x2513bbc24cc5146143a4ca2143a4c89, 0x2513bbc26681a0615677cc015677ca7],
  #[0x2513bbc2654e1a515739200157391e7, 0x2513bbc25ff2063154133fa154133e1, 0x2513bbc2773fd4e1695c3891695c370, 0x2513bbc271fe5231652593f16525926, 0x2513bbc2674522315bf4b0215bf4ae9, 0x2513bbc27c70efc16b8ab4d16b8ab34, 0x2513bbc2807ed4017514e1617514dfd]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 39 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 7 = true := by decide +kernel
private theorem tested : checkRange 0 test 39 = true :=
  (checked_append 0 test 16 23 part0 (checked_append 16 test 16 7 part16 part32))

theorem physical : PhysicalRow 39 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 39 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 39 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row39

namespace Row40

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc00f19cff0091c14d0091c134, 0x2513bbc01c5bce3013eb068013eb04f, 0x2513bbc02c03e18019726f7019726de, 0x2513bbc03d3b36a01f6fa1801f6f9ff, 0x2513bbc0150835700e8200b00e81ff2, 0x2513bbc019ce6d10111cd390111cd20, 0x2513bbc024965e0012890d3012890ba, 0x24cbb0a02157ab4012698540126983b, 0x2513bbc025244a0012b1ff0012b1fd7, 0x2513bbc0392d4ad01df17bd01df17a4, 0x2513bbc024c17b3012b1ff0012b1fd7, 0x2513bbc0320fe2501ce73fa01ce73e1, 0x24cbb0a04161d8a021a5a36021a5a1d, 0x2513bbc0af511b205b7cc3e05b7cc25, 0x2513bbc0dba9958073f0561073f0548, 0x2513bbc0b9fd5670616d7650616d74c],
  #[0x2513bbc0ba6bfc7061354570613543e, 0x2513bbc0e2a2bb1078db893078db87a, 0x2513bbc0f761b610850315208503139, 0x24cbb0a0f0cf81d07fad75507fad73c, 0x2513bbc0f7b3a93085291ab08529192, 0x2513bbc0d0075e106df387406df385b, 0x2513bbc0d7be9b5072b7dbb072b7da2, 0x23e80110ec8443507ef23e907ef23d0, 0x2513bbc14bc92780e121be20e121bc9, 0x2513bbc159881e60ef08a790ef08a60, 0x2513bbc15882fa70ed4d63d0ed4d624, 0x2513bbc14a1b0a20deb4fda0deb4fc1, 0x2513bbc276722d715ea0e1915ea0e00, 0x2513bbc27e5905816a0dcc816a0dcaf, 0x2513bbc25bf377014abb1d514abb1bc, 0x2513bbc2730539415d357d515d357bc],
  #[0x2513bbc272acffc15e35fa015e35f87, 0x2513bbc26cd89e015c1563615c1561d, 0x2513bbc2813a7b4171659ab17165992, 0x2513bbc27f0ac3016c43e0f16c43df6, 0x2513bbc274fd10a163fb1b0163fb197, 0x2513bbc286bd29717271bbd17271ba4, 0x2513bbc28ab67cc17d1e58d17d1e574, 0x2513bbc0520882223b37e2223b37e09]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 40 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 8 = true := by decide +kernel
private theorem tested : checkRange 0 test 40 = true :=
  (checked_append 0 test 16 24 part0 (checked_append 16 test 16 8 part16 part32))

theorem physical : PhysicalRow 40 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 40 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 40 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row40

namespace Row41

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc025eb701013c1215013c11fc, 0x2513bbc0342465601e5a63f01e5a626, 0x2513bbc01b3c4b601284c0d01284bf4, 0x2513bbc010166e7009624c8009624af, 0x2513bbc03280dec01bd892801bd890f, 0x2513bbc029a1450018094540180943b, 0x2513bbc00c6024f0063d9d50063d9bc, 0x24cbb0a0197fc810101398a01013971, 0x2513bbc00c744bc006660c4006660ab, 0x2513bbc015ac18700ee48e200ee48c9, 0x2513bbc00c9cd19006c016a006c0151, 0x2513bbc01ef35fa015b24a9015b2490, 0x24cbb0a017b7c7900dc3c8200dc3c69, 0x2513bbc083be0cd0437985d04379844, 0x2513bbc0b26d87705c1a8ed05c1a8d4, 0x2513bbc08d903f104908fef04908fd6],
  #[0x2513bbc08df8955048bc12c048bc113, 0x2513bbc0b83da150607da940607da7b, 0x2513bbc0ce9d29b06cccece06ccceb5, 0x24cbb0a0c9ce2c60681399006813977, 0x2513bbc0d17852706dbd61806dbd5ff, 0x2513bbc0a75a4cb0569e0c90569e0b0, 0x2513bbc0acb2f2c05a4e1de05a4e1c5, 0x23e80110c4076f2067153db067153c2, 0x2513bbc132204e00cfd012e0cfd0115, 0x2513bbc140e60bc0dd8826d0dd88254, 0x2513bbc13ff57510dc909250dc9090c, 0x2513bbc130a36410ce2034f0ce20336, 0x2513bbc26c7bd721561869c15618683, 0x2513bbc273c0e8b160cf6bd160cf6a4, 0x2513bbc2505497b14244d7714244d5e, 0x2513bbc266d26c41548b47d1548b464],
  #[0x2513bbc269114e7156a38c9156a38b0, 0x2513bbc264183c91534364e15343635, 0x2513bbc27ae2ead169038bb169038a2, 0x2513bbc2727ec9f163ca6f9163ca6e0, 0x2513bbc269cd13015ba30a015ba3087, 0x2513bbc27df5eb616a5775316a5773a, 0x2513bbc281582f017449d6817449d4f, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc0563df1723b1da0123b1d9e8]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 41 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 9 = true := by decide +kernel
private theorem tested : checkRange 0 test 41 = true :=
  (checked_append 0 test 16 25 part0 (checked_append 16 test 16 9 part16 part32))

theorem physical : PhysicalRow 41 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 41 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 41 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row41

theorem rows0To42 : RowRange 0 42 :=
  (join_rows 0 32 10 (join_rows 0 16 16 (join_rows 0 8 8 (join_rows 0 4 4 (join_rows 0 2 2 (join_rows 0 1 1 (singleton_row 0 Row0.physical) (singleton_row 1 Row1.physical)) (join_rows 2 1 1 (singleton_row 2 Row2.physical) (singleton_row 3 Row3.physical))) (join_rows 4 2 2 (join_rows 4 1 1 (singleton_row 4 Row4.physical) (singleton_row 5 Row5.physical)) (join_rows 6 1 1 (singleton_row 6 Row6.physical) (singleton_row 7 Row7.physical)))) (join_rows 8 4 4 (join_rows 8 2 2 (join_rows 8 1 1 (singleton_row 8 Row8.physical) (singleton_row 9 Row9.physical)) (join_rows 10 1 1 (singleton_row 10 Row10.physical) (singleton_row 11 Row11.physical))) (join_rows 12 2 2 (join_rows 12 1 1 (singleton_row 12 Row12.physical) (singleton_row 13 Row13.physical)) (join_rows 14 1 1 (singleton_row 14 Row14.physical) (singleton_row 15 Row15.physical))))) (join_rows 16 8 8 (join_rows 16 4 4 (join_rows 16 2 2 (join_rows 16 1 1 (singleton_row 16 Row16.physical) (singleton_row 17 Row17.physical)) (join_rows 18 1 1 (singleton_row 18 Row18.physical) (singleton_row 19 Row19.physical))) (join_rows 20 2 2 (join_rows 20 1 1 (singleton_row 20 Row20.physical) (singleton_row 21 Row21.physical)) (join_rows 22 1 1 (singleton_row 22 Row22.physical) (singleton_row 23 Row23.physical)))) (join_rows 24 4 4 (join_rows 24 2 2 (join_rows 24 1 1 (singleton_row 24 Row24.physical) (singleton_row 25 Row25.physical)) (join_rows 26 1 1 (singleton_row 26 Row26.physical) (singleton_row 27 Row27.physical))) (join_rows 28 2 2 (join_rows 28 1 1 (singleton_row 28 Row28.physical) (singleton_row 29 Row29.physical)) (join_rows 30 1 1 (singleton_row 30 Row30.physical) (singleton_row 31 Row31.physical)))))) (join_rows 32 8 2 (join_rows 32 4 4 (join_rows 32 2 2 (join_rows 32 1 1 (singleton_row 32 Row32.physical) (singleton_row 33 Row33.physical)) (join_rows 34 1 1 (singleton_row 34 Row34.physical) (singleton_row 35 Row35.physical))) (join_rows 36 2 2 (join_rows 36 1 1 (singleton_row 36 Row36.physical) (singleton_row 37 Row37.physical)) (join_rows 38 1 1 (singleton_row 38 Row38.physical) (singleton_row 39 Row39.physical)))) (join_rows 40 1 1 (singleton_row 40 Row40.physical) (singleton_row 41 Row41.physical))))

#print axioms rows0To42
run_cmd do
  for n in #[``Row0.physical, ``Row1.physical, ``Row2.physical, ``Row3.physical, ``Row4.physical, ``Row5.physical, ``Row6.physical, ``Row7.physical, ``Row8.physical, ``Row9.physical, ``Row10.physical, ``Row11.physical, ``Row12.physical, ``Row13.physical, ``Row14.physical, ``Row15.physical, ``Row16.physical, ``Row17.physical, ``Row18.physical, ``Row19.physical, ``Row20.physical, ``Row21.physical, ``Row22.physical, ``Row23.physical, ``Row24.physical, ``Row25.physical, ``Row26.physical, ``Row27.physical, ``Row28.physical, ``Row29.physical, ``Row30.physical, ``Row31.physical, ``Row32.physical, ``Row33.physical, ``Row34.physical, ``Row35.physical, ``Row36.physical, ``Row37.physical, ``Row38.physical, ``Row39.physical, ``Row40.physical, ``Row41.physical] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
