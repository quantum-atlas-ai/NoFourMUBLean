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

namespace Row59

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc10dc44120bac32af0bac3296, 0x2513bbc119359ea0c868dff0c868de6, 0x2513bbc118753360c24f3c00c24f3a7, 0x2513bbc1030c8610b302f770b302f5e, 0x2513bbc11e986aa0c5e5a540c5e5a3b, 0x2513bbc109392ff0bc0bbb00bc0bb97, 0x2513bbc121a2ef70c1795210c179508, 0x24cbb0a12cf2c3e0cf92bff0cf92be6, 0x2513bbc10ec6f620bb5e72a0bb5e711, 0x2513bbc1176df9e0c6c5dfd0c6c5de4, 0x2513bbc11826ff60bd8704e0bd87035, 0x2513bbc119650720c5ffc320c5ffc19, 0x24cbb0a12ba95c50c9e87410c9e8728, 0x2513bbc25358d0a14fd3ee814fd3ecf, 0x2513bbc25119fb914985f5714985f3e, 0x2513bbc261bdc5a157a6b22157a6b09],
  #[0x2513bbc257ebeb114d5434e14d54335, 0x2513bbc250167251440d76b1440d752, 0x2513bbc22ea1d23132129381321291f, 0x24cbb0a2423d86e13a120ed13a120d4, 0x2513bbc227c08d9131ecb4c131ecb33, 0x2513bbc24ae607614c9690214c968e9, 0x2513bbc235c523313a6c92113a6c908, 0x23e80112436ec5a1422dc0a1422dbf1, 0x2513bbc05f904b90b28288e0b282875, 0x2513bbc06f57ac60b2412850b24126c, 0x2513bbc073e62660b71d4420b71d429, 0x2513bbc05a43a0c0b554a7a0b554a61, 0x2513bbc0ac3b47e05c2966205c29649, 0x2513bbc07d97c67043f34f0043f34d7, 0x2513bbc0b7cdfe6063360a206336089, 0x2513bbc09cbc895055e016d055e0154],
  #[0x2513bbc09e19449055034230550340a, 0x2513bbc09889a3505034f9605034f7d, 0x2513bbc077e1d2e03e5d1dc03e5d1c3, 0x2513bbc073f389a043411a40434118b, 0x2513bbc07656cb7041f5e74041f5e5b, 0x2513bbc08182d67045bd2cc045bd2b3, 0x2513bbc052902c802eac05002eac037, 0x2513bbc1a6db9110dc47bdd0dc47bc4, 0x2513bbc1b4e20430e2611770e26115e, 0x2513bbc1c872ca80edfc0740edfc05b, 0x2513bbc1c4551e60ed385ef0ed385d6, 0x2513bbc19af6a6c0db70d930db70d7a, 0x2513bbc1b92caa20e309c5f0e309c46, 0x24cbb0a1a801f3b0dc3b4ee0dc3b4d5, 0x2513bbc1d67cea90f4d35830f4d356a, 0x2513bbc1ec45f9610057e7710057e5e],
  #[0x2513bbc1ba5778a0ecc14250ecc140c, 0x2513bbc1c81683d0ee66a180ee669ff, 0x2513bbc1fd567f4107b0abe107b0aa5, 0x23e80111df817680fa4eb9a0fa4eb81, 0x19665801c5a86c80ede172b0ede1712, 0x2513bbc09449009238f1965238f194c, 0x2513bbc08edcfbd2392e6262392e60d, 0x2513bbc0b0d29412378cad82378cabf, 0x2513bbc0ad8c572237b866a237b8651, 0x2513bbc090f4170239150b023915097, 0x24cbb0a0d27ac17235860242358600b]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 59 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 11 = true := by decide +kernel
private theorem tested : checkRange 0 test 59 = true :=
  (checked_append 0 test 32 27 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 11 part32 part48))

theorem physical : PhysicalRow 59 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 59 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 59 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row59

namespace Row60

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0f7d55110abe86bc0abe86a3, 0x2513bbc1078eda40b9d13200b9d1307, 0x2513bbc105e22af0b489de00b489dc7, 0x2513bbc0ed8f2020a414ece0a414eb5, 0x2513bbc10a101520b6f2d8e0b6f2d75, 0x2513bbc0f5bf6ab0ac9f4b90ac9f4a0, 0x2513bbc109c60c10b21bb0b0b21baf2, 0x24cbb0a119799570c09d0460c09d02d, 0x2513bbc0f8823410ab43b9e0ab43b85, 0x2513bbc1055af610b73dd1e0b73dd05, 0x2513bbc100e4e250ad635910ad63578, 0x2513bbc107995290b723df20b723dd9, 0x24cbb0a1177d1cd0bb23d580bb23d3f, 0x2513bbc25b5429115e3d24a15e3d231, 0x2513bbc25ad102e15875b0315875aea, 0x2513bbc2699b6aa1658ce371658ce1e],
  #[0x2513bbc2631c2cf15c461ab15c46192, 0x2513bbc25d20d4a152e79f1152e79d8, 0x2513bbc23ccfadd141667c1141667a8, 0x24cbb0a250263f9149f34f1149f34d8, 0x2513bbc23361d9314172f5f14172f46, 0x2513bbc25120ca515aff50315aff4ea, 0x2513bbc241fe33e1492446c14924453, 0x23e801124cf35db1506b0a51506b08c, 0x2513bbc07370ba40aa90fac0aa90f93, 0x2513bbc086bc5070aad132c0aad1313, 0x2513bbc08f1f9290b1449880b14496f, 0x2513bbc07455b9e0aefd6d60aefd6bd, 0x2513bbc0d4a976c0736851d07368504, 0x2513bbc0a9014f205b5419c05b54183, 0x2513bbc0e0f205b07a5cbb707a5cb9e, 0x2513bbc0c52604806c9deae06c9de95],
  #[0x2513bbc0c91b2cc06c026e706c026ce, 0x2513bbc0c3bd53e067eb9b1067eb998, 0x2513bbc0a47b66e0563b1760563b15d, 0x2513bbc09df111e058f0c35058f0c1c, 0x2513bbc0a25b04f05860ada05860ac1, 0x2513bbc0ac1a13805cd371f05cd3706, 0x2513bbc07e857660451739004517377, 0x2513bbc183bee6b0cafc0350cafc01c, 0x2513bbc193530180d0b21ae0d0b2195, 0x2513bbc1a6820e10dc3e4470dc3e42e, 0x2513bbc1a2d3eb00dc47bdd0dc47bc4, 0x2513bbc1784e4180ca965220ca96509, 0x2513bbc195e6b9f0d1002a10d100288, 0x24cbb0a1858f8800ca9a4550ca9a43c, 0x2513bbc1b3bec990e34b34d0e34b334, 0x2513bbc1cbc36f40eee14040eee13eb],
  #[0x2513bbc197e6f620dc1ac4f0dc1ac36, 0x2513bbc1a517b9f0dd1b0d60dd1b0bd, 0x2513bbc1dbc36340f5afaa80f5afa8f, 0x23e80111bd39d360e8693820e869369, 0x19665801a3dde4a0dc62ed30dc62eba, 0x2513bbc0563223c23b1db3223b1db19, 0x2513bbc07a7f3a0239fe90f239fe8f6, 0x2513bbc0888c0252397376c23973753, 0x2513bbc09a6041e238abb31238abb18, 0x2513bbc08abb9ed2395a21d2395a204, 0x24cbb0a0a0d0b062385d7512385d738, 0x2513bbc0563223d23b1db3223b1db19]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 60 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 12 = true := by decide +kernel
private theorem tested : checkRange 0 test 60 = true :=
  (checked_append 0 test 32 28 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 12 part32 part48))

theorem physical : PhysicalRow 60 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 60 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 60 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row60

namespace Row61

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc11071f4f0bd1d17d0bd1d164, 0x2513bbc11e6d9630cacd2340cacd21b, 0x2513bbc11eabe180c5d74050c5d73ec, 0x2513bbc1062003d0b47db8b0b47db72, 0x2513bbc12192fa80c8abd3f0c8abd26, 0x2513bbc10dba3890bdd101e0bdd1005, 0x2513bbc1204b7f00c27d9f70c27d9de, 0x24cbb0a12dfc6870d0bf41f0d0bf406, 0x2513bbc10dc44120bac32af0bac3296, 0x2513bbc1193983a0c6661dc0c6661c3, 0x2513bbc1173f09a0bdd101e0bdd1005, 0x2513bbc11e60ffd0c7f9a570c7f9a3e, 0x24cbb0a12d147500cb611300cb61117, 0x2513bbc2675962c15fc00b515fc009c, 0x2513bbc266351f31594cc391594cc20, 0x2513bbc27419eb01667ec831667ec6a],
  #[0x2513bbc26b8643b15d3648d15d36474, 0x2513bbc2656049815331f7615331f5d, 0x2513bbc247a326b141a2869141a2850, 0x24cbb0a2596e67614abd9d014abd9b7, 0x2513bbc241434de1422b4ab1422b492, 0x2513bbc26032e6f15c5ed2d15c5ed14, 0x2513bbc24d9dd01149e5503149e54ea, 0x23e801125a3ecb615119f1215119ef9, 0x2513bbc067279ef0adc59c40adc59ab, 0x2513bbc0724694c0abb72290abb7210, 0x2513bbc0740a11e0b1cde900b1cde77, 0x2513bbc05e396930b1cd9a60b1cd98d, 0x2513bbc0ce2f2a406d2297806d2295f, 0x2513bbc0a333b95054fd62f054fd616, 0x2513bbc0d715426072c82e2072c82c9, 0x2513bbc0bed14e1065e210a065e20f1],
  #[0x2513bbc0bac5827062b4f89062b4f70, 0x2513bbc0bbb7a9a061a34ce061a34b5, 0x2513bbc09b9aacc04fff51a04fff501, 0x2513bbc0923836f04f4a95404f4a93b, 0x2513bbc095d69d504f503ba04f503a1, 0x2513bbc0a27cf61055478b80554789f, 0x2513bbc074edcac03d03d3203d03d19, 0x2513bbc1a4edadb0d70a1690d70a150, 0x2513bbc1b320a390dd2900d0dd28ff4, 0x2513bbc1c7812270e9314460e93142d, 0x2513bbc1c49c8850e89bf880e89bf6f, 0x2513bbc19d3dfc40d6941050d6940ec, 0x2513bbc1b59d2b20dd9dbce0dd9dbb5, 0x24cbb0a1a6e1ce10d6d9ffb0d6d9fe2, 0x2513bbc1d2e3c280efc3d440efc3d2b, 0x2513bbc1eae31a10fbbd2070fbbd1ee],
  #[0x2513bbc1bc906470e8857ba0e8857a1, 0x2513bbc1c6b053a0e9802210e980208, 0x2513bbc1f86b6811028447c10284463, 0x23e80111de6ea670f5a58010f5a57e8, 0x19665801c6622790e92c3790e92c360, 0x2513bbc07a3cf7d239ff2a0239ff287, 0x2513bbc091631a323913d8f23913d76, 0x2513bbc075b89cd23a2a1a123a2a188, 0x2513bbc08f2366f2392da372392da1e, 0x2513bbc07e17f84239dbf3d239dbf24, 0x24cbb0a0b2365ab237744dd237744c4, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc0578a17c23b14f8823b14f6f]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 61 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 13 = true := by decide +kernel
private theorem tested : checkRange 0 test 61 = true :=
  (checked_append 0 test 32 29 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 13 part32 part48))

theorem physical : PhysicalRow 61 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 61 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 61 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row61

namespace Row62

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc1058e41e0b281a6a0b281a51, 0x2513bbc113bd85e0c0bab810c0bab68, 0x2513bbc1114c2500b9d503a0b9d5021, 0x2513bbc0fae46910aa2b8190aa2b800, 0x2513bbc11756b840bea1fc20bea1fa9, 0x2513bbc102d766e0b4f3d140b4f3cfb, 0x2513bbc118fd7fd0b89c9e90b89c9d0, 0x24cbb0a1273969a0c755b2c0c755b13, 0x2513bbc107ac3c60b2ec60b0b2ec5f2, 0x2513bbc112dadaf0bf107410bf10728, 0x2513bbc110617790b5b07ea0b5b07d1, 0x2513bbc113e66870bea1fc20bea1fa9, 0x24cbb0a124df4740c16ce940c16ce7b, 0x2513bbc25c6257b157f4ebe157f4ea5, 0x2513bbc259770bb15058c4b15058c32, 0x2513bbc26a67a6915f075e815f075cf],
  #[0x2513bbc261c6040154f54b0154f5497, 0x2513bbc25a6342914ad185114ad1838, 0x2513bbc2398db0f138dfff9138dffe0, 0x24cbb0a24c1409514108b1f14108b06, 0x2513bbc2319d7a9138f7262138f7249, 0x2513bbc25296688153dc82d153dc814, 0x2513bbc241434de1422b4ab1422b492, 0x23e801124d0a7cb1491296e14912955, 0x2513bbc065ae08e0b14adde0b14adc5, 0x2513bbc07e44f300b2441730b24415a, 0x2513bbc08a679d10b84ffd90b84ffc0, 0x2513bbc06b443490b554a790b554a60, 0x2513bbc0b7c27dc06209e1906209e00, 0x2513bbc08aa94e8049f08f6049f08dd, 0x2513bbc0c4de7e906986da406986d8b, 0x2513bbc0a9b90f005c3d97505c3d95c],
  #[0x2513bbc0aa67b4305a76f3b05a76f22, 0x2513bbc0a59309e0567c6d20567c6b9, 0x2513bbc08420a2d0443676a04436751, 0x2513bbc080a005b048691240486910b, 0x2513bbc083f0291047917d0047917b7, 0x2513bbc08d52fa604b3768d04b37674, 0x2513bbc05ef81e0033b3db7033b3d9e, 0x2513bbc1a389d320dbf30d50dbf30bc, 0x2513bbc1b3152980e1d6c870e1d6c6e, 0x2513bbc1c5523560ed78d760ed78d5d, 0x2513bbc1c14b2a20ecb08f20ecb08d9, 0x2513bbc198d0d900db251a10db25188, 0x2513bbc1b714b330e2e1c990e2e1c80, 0x24cbb0a1a794b5a0dc178fc0dc178e3, 0x2513bbc1d124f960f4635d80f4635bf, 0x2513bbc1e944fa10ffe5b2a0ffe5b11],
  #[0x2513bbc1b641f6d0ec5a96e0ec5a955, 0x2513bbc1c49faa50ee4ddc90ee4ddb0, 0x2513bbc1f92e46c1075ac381075ac1f, 0x23e80111dce73a60fa3fde20fa3fdc9, 0x19665801c493c2f0edc74440edc742b, 0x2513bbc075b89cb23a2a1a023a2a187, 0x2513bbc0520882223b37e2123b37e08, 0x2513bbc08f2366d2392da372392da1e, 0x2513bbc075b89cd23a2a1a123a2a188, 0x2513bbc064da1f523ab57a923ab5790, 0x24cbb0a0a0d0b062385d7502385d737, 0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc064da1f523ab57a923ab5790, 0x2513bbc0618086323acf58423acf56b]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 62 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 14 = true := by decide +kernel
private theorem tested : checkRange 0 test 62 = true :=
  (checked_append 0 test 32 30 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 14 part32 part48))

theorem physical : PhysicalRow 62 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 62 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 62 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row62

namespace Row63

noncomputable def bounds : Array (Array Nat) := #[
  #[0x23e8011106c4c970b8841970b88417e, 0x23e8011113b250c0c5edf7a0c5edf61, 0x23e8011114ac17f0c183c5e0c183c45, 0x23e80110fbfe6ec0b0b43de0b0b43c5, 0x23e8011118180f00c4c1dcf0c4c1db6, 0x23e8011102eeedf0b9fbb1c0b9fbb03, 0x23e801111756b840bea1fc20bea1fa9, 0x239ff5f123f33f60cc96cc10cc96ca8, 0x23e8011103d763c0b6faa840b6faa6b, 0x23e801110e0e5ca0c31a4780c31a45f, 0x23e801110dc44120bac32af0bac3296, 0x23e80111136d19d0c48d6e80c48d6cf, 0x239ff5f123678850c834ef40c834edb, 0x23e801125a0fa90158bc3da158bc3c1, 0x23e8011258747f2152718db152718c2, 0x23e8011268989051602eaa51602ea8c],
  #[0x23e801125f349d21563fced1563fcd4, 0x23e8011258f536014d0701b14d07002, 0x23e801123778bbe13b057df13b057c6, 0x239ff5f24b99e82143d98ce143d98b5, 0x23e80112302388a13b4436a13b44351, 0x23e8011251816aa1557db0e1557daf5, 0x23e801123e30b3c1436100314360fea, 0x22bc46724c15ebf14b2813a14b28121, 0x23e8011067a53f40afc51600afc5147, 0x23e80110744fc490ae130290ae13010, 0x23e8011074290080b3bee240b3bee0b, 0x23e801105c90b6e0b3645080b3644ef, 0x23e80110cc4b6be06d790b406d7909b, 0x23e801109f33f81055038ae05503895, 0x23e80110d70caa4074272b40742729b, 0x23e80110bd3e275066f294c066f2933],
  #[0x23e80110bdf430b065a55d6065a55bd, 0x23e80110b9fb65b061f3c88061f3c6f, 0x23e801109aa0d3f0505d0560505d03d, 0x23e80110929fffb05246acc05246ab3, 0x23e8011096e40e80523063f05230626, 0x23e80110a2a683a056d612f056d6116, 0x23e80110737a87203ebccfe03ebcce5, 0x23e8011193ee8a10d05604e0d056035, 0x23e80111a1b12f50d6757b00d675797, 0x23e80111b61716e0e1e11150e1e10fc, 0x23e80111b3152980e1d6c870e1d6c6e, 0x23e801118aa4d2a0cfe82e30cfe82ca, 0x23e80111a5f74530d6f3e0a0d6f3df1, 0x239ff5f1966e69a0d0bf4200d0bf407, 0x23e80111c3a5e120e8cd8250e8cd80c, 0x23e80111db177b90f4e05f90f4e05e0],
  #[0x23e80111aa6568c0e1359f30e1359da, 0x23e80111b714b330e2e1c990e2e1c80, 0x23e80111eb5a2550fbd94a10fbd9488, 0x22bc4671cf2fa640eeaa56f0eeaa556, 0x183a9d61b5a8ed00e2a339a0e2a3381, 0x23e801107a3cf7a239ff2a0239ff287, 0x23e801107d1dfe0239e4cfe239e4ce5, 0x23e8011080e6cc9239c18e9239c18d0, 0x23e801107a7f39e239fe90e239fe8f5, 0x23e80110578a17b23b14f8823b14f6f, 0x239ff5f0aa70200237dcd30237dcd17, 0x23e80110520882223b37e2223b37e09, 0x23e80110662393823aac7b623aac79d, 0x23e801104abdbc223b6349d23b63484, 0x23e8011052215a123b37bbf23b37ba6]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 63 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 15 = true := by decide +kernel
private theorem tested : checkRange 0 test 63 = true :=
  (checked_append 0 test 32 31 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 15 part32 part48))

theorem physical : PhysicalRow 63 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 63 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 63 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row63

namespace Row64

noncomputable def bounds : Array (Array Nat) := #[
  #[0x210b5bb10ab77fc0b61c2920b61c279, 0x210b5bb119c367c0c3d40ed0c3d40d4, 0x210b5bb116671d80bebc20d0bebc1f4, 0x210b5bb10147b5d0af0460d0af045f4, 0x210b5bb11c7e8080c1ee0cc0c1ee0b3, 0x210b5bb108ba0c00b7805780b78055f, 0x210b5bb11fd540e0bdc42c10bdc42a8, 0x20c350912ea628d0cc0855b0cc08542, 0x210b5bb10efc39d0b6a954f0b6a9536, 0x210b5bb11b392660c3240470c32402e, 0x210b5bb1176b95a0b9bfd380b9bfd1f, 0x210b5bb11aa0c210c2b1ed30c2b1eba, 0x20c350912c97b9e0c775f0c0c775ef3, 0x210b5bb26867e0a164cbad3164cbaba, 0x210b5bb267104a015f361e315f361ca, 0x210b5bb274f367d16d471a216d47189],
  #[0x210b5bb26ebf03c162e8053162e803a, 0x210b5bb268f757315aaf5aa15aaf591, 0x210b5bb24aa791a1487ce8b1487ce72, 0x20c350925ccd2db15040d1715040cfe, 0x210b5bb2423a3e8147a91ec147a91d3, 0x210b5bb25edda251619d8c91619d8b0, 0x210b5bb2505e0f915065a12150659f9, 0x1fdfa1025ad102e15875b0315875aea, 0x210b5bb071bcfca0ad1ad410ad1ad28, 0x210b5bb073d163f0abb39200abb3907, 0x210b5bb06fb75520b01f51c0b01f503, 0x210b5bb063e75880af6f05a0af6f041, 0x210b5bb0c60897506c7d19306c7d17a, 0x210b5bb09a243b60549df7b0549df62, 0x210b5bb0d0e08d1072eaa81072eaa68, 0x210b5bb0b622752066022a30660228a],
  #[0x210b5bb0b80f02c064da7b4064da79b, 0x210b5bb0b5c12a7061105a70611058e, 0x210b5bb096e3e0d04fc596404fc594b, 0x210b5bb08d766ee052b7363052b734a, 0x210b5bb091f13be051c470d051c46f4, 0x210b5bb09d3669b05673215056731fc, 0x210b5bb06ff441503f4546e03f45455, 0x210b5bb174f704d0c4071f30c4071da, 0x210b5bb183f8a6f0c9cfe3f0c9cfe26, 0x210b5bb1985d34f0d6094bf0d6094a6, 0x210b5bb193a96920d4d76400d4d7627, 0x210b5bb1691945b0c3da3510c3da338, 0x210b5bb1885658e0cab049a0cab0481, 0x20c3509176c63b30c3bc7710c3bc758, 0x210b5bb1a6c0ed00dca94d80dca94bf, 0x210b5bb1be2063b0e7f18760e7f185d],
  #[0x210b5bb189961120d5687790d568760, 0x210b5bb197cda160d6538ce0d6538b5, 0x210b5bb1d0519870ef5a0480ef5a02f, 0x1fdfa101b102d110e295db60e295d9d, 0x155df7f195d4ccc0d5d83cd0d5d83b4, 0x210b5bb0662393823aac7b623aac79d, 0x210b5bb0650273323ab52e023ab52c7, 0x210b5bb0914792c2391424f23914236, 0x210b5bb09b21516238a2eed238a2ed4, 0x210b5bb0618086223acf58423acf56b, 0x20c35090aafcb19237db085237db06c, 0x210b5bb0578a17b23b14f8823b14f6f, 0x210b5bb052215a123b37bbe23b37ba5, 0x210b5bb0650273323ab52e023ab52c7, 0x210b5bb0578a17c23b14f8823b14f6f, 0x1fdfa100563223d23b1db3223b1db19]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 64 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem tested : checkRange 0 test 64 = true :=
  (checked_append 0 test 32 32 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 16 part32 part48))

theorem physical : PhysicalRow 64 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 64 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 64 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row64

namespace Row65

noncomputable def bounds : Array (Array Nat) := #[
  #[0x24cbb0a1074cb890b52a8220b52a809, 0x24cbb0a117d87c10c345d480c345d2f, 0x24cbb0a11691fbe0bd937790bd93760, 0x24cbb0a0fd127170abefdea0abefdd1, 0x24cbb0a1194a6740c19e8560c19e83d, 0x24cbb0a106478140b6f5c560b6f5c3d, 0x24cbb0a116add7f0b9d503a0b9d5021, 0x2483a58127300a50c893e510c893e38, 0x24cbb0a1058e41e0b281a6a0b281a51, 0x24cbb0a1137e9910bebc20d0bebc1f4, 0x24cbb0a10e6afe10b62e3a30b62e38a, 0x24cbb0a117d0a990c0b9b210c0b9b08, 0x2483a5812553c1a0c2f89690c2f8950, 0x24cbb0a26f483381679b2731679b25a, 0x24cbb0a26db980415fd055815fd053f, 0x24cbb0a27bd42b116d96a2816d96a0f],
  #[0x24cbb0a274680a81648dc291648dc10, 0x24cbb0a26eebe4b159ab4c6159ab4ad, 0x24cbb0a251c79d914826c4914826c30, 0x2483a58262742fc15165d2815165d0f, 0x24cbb0a24a466c2148ec091148ec078, 0x24cbb0a266ef7ef163596ef163596d6, 0x24cbb0a258322bb151625541516253b, 0x239ff5f2630ea01157b7c97157b7c7e, 0x24cbb0a06b3bf450ac8f2410ac8f228, 0x24cbb0a07f753690abc1a2e0abc1a15, 0x24cbb0a0891d0db0b30a0c90b30a0b0, 0x24cbb0a06cf97e70b1d05af0b1d0596, 0x24cbb0a0d8b817a073442740734425b, 0x24cbb0a0afa471805b9b45005b9b437, 0x24cbb0a0e32fac907971101079710e8, 0x24cbb0a0caf871406c94fdd06c94fc4],
  #[0x24cbb0a0c66bf66068b900d068b8ff4, 0x24cbb0a0c7edc820684812106848108, 0x24cbb0a0a7375020564fb800564fb67, 0x24cbb0a09efc8ae0558ab570558ab3e, 0x24cbb0a0a35c983055e69f8055e69df, 0x24cbb0a0adb9bc005b4bf7a05b4bf61, 0x24cbb0a081c2a6a04366fb004366f97, 0x24cbb0a1a106da70d6d45b70d6d459e, 0x24cbb0a1b0a41e40dcd0e460dcd0e2d, 0x24cbb0a1c3a5e120e8cd8250e8cd80c, 0x24cbb0a1c0d2b9e0e835e970e835e7e, 0x24cbb0a19a7908d0d66c7be0d66c7a5, 0x24cbb0a1b2f88020dd80c720dd80c59, 0x2483a581a5e764b0d6cc8790d6cc860, 0x24cbb0a1ccf18640ef599390ef59920, 0x24cbb0a1e71c8670fb583700fb58357],
  #[0x24cbb0a1b7bd4250e8381400e838127, 0x24cbb0a1c2a803e0e9665090e9664f0, 0x24cbb0a1f3acefc1021e9cc1021e9b3, 0x239ff5f1db396060f58ea360f58ea1d, 0x191e4ce1c4aaf120e91ddb70e91dd9e, 0x24cbb0a0618086323acf58423acf56b, 0x24cbb0a0650273423ab52e023ab52c7, 0x24cbb0a04abdbc223b6349d23b63484, 0x24cbb0a052215a123b37bbe23b37ba5, 0x24cbb0a0578a17b23b14f8823b14f6f, 0x2483a5807d1dfe3239e4cfe239e4ce5, 0x24cbb0a07a8fb2b239fe6ad239fe694, 0x24cbb0a072dd18823a43fe423a43fcb, 0x24cbb0a04abdbc223b6349d23b63484, 0x24cbb0a052215a123b37bbf23b37ba6, 0x239ff5f05b57c5623afaf7b23afaf62],
  #[0x20c3509071b431a23a4d08723a4d06e]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 65 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 1 = true := by decide +kernel
private theorem tested : checkRange 0 test 65 = true :=
  (checked_append 0 test 32 33 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 17 part32 (checked_append 48 test 16 1 part48 part64)))

theorem physical : PhysicalRow 65 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 65 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 65 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row65

namespace Row66

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0000003e0000000d00000000, 0x2513bbc00f4b156006fd1ce006fd1b5, 0x2513bbc036d73e2018bc62a018bc611, 0x2513bbc01dff2f700fbe39900fbe380, 0x2513bbc018cbff000b01f0200b01ee9, 0x2513bbc00be6f720063d9d50063d9bc, 0x2513bbc03ed8f1d01c13eed01c13ed4, 0x24cbb0a04d8361b022c0ee9022c0ed0, 0x2513bbc00d9f0750063d9d50063d9bc, 0x2513bbc035113c801893c5801893c3f, 0x2513bbc024195eb0105e96b0105e952, 0x2513bbc0350ec05018784d7018784be, 0x24cbb0a074828ac0342ab000342aae7, 0x2513bbc1ac21d1c12fd1a1412fd19fb, 0x2513bbc1910eba6123643ff123643e6, 0x2513bbc1895a4cc130d555b130d5542],
  #[0x2513bbc19b649bf12f2211a12f22101, 0x2513bbc180de5041252222012522207, 0x2513bbc18e04a8d11a89bb611a89b9d, 0x24cbb0a192e6c5a118cd538118cd51f, 0x2513bbc19b329c8113e5c31113e5c18, 0x2513bbc19eac769122fd56a122fd551, 0x2513bbc19b3acc71242d4ae1242d495, 0x23e80111847256b11de30bb11de30a2, 0x2513bbc164d1fe40fc3f8ca0fc3f8b1, 0x2513bbc15776ec80fa9afab0fa9af92, 0x2513bbc156762120fe18e520fe18e39, 0x2513bbc16493fe40feeaaa50feeaa8c, 0x2513bbc0633445a02ca5bfd02ca5be4, 0x2513bbc064ad1790306064f03060636, 0x2513bbc03a7fcb901e3b65001e3b637, 0x2513bbc0624813c02df6af302df6ada],
  #[0x2513bbc07dc490e03a0b87103a0b858, 0x2513bbc048c91b1025f02ae025f0295, 0x2513bbc07c3a0c303b91ba203b91b89, 0x2513bbc08cb123104108a15041089fc, 0x2513bbc070c07ea03894e1003894df7, 0x2513bbc097f9098045035940450357b, 0x2513bbc0983735c0485836004858347, 0x2513bbc1b62c76c1333319f13333186, 0x2513bbc19ef54941270041f12700406, 0x2513bbc1b8ceec1132756441327562b, 0x2513bbc1a7b0ef6131c1c00131c1be7, 0x2513bbc1c21636e13c519cf13c519b6, 0x2513bbc1ace24ea129ca832129ca819, 0x24cbb0a19e6d16e12756d0b12756cf2, 0x2513bbc1b77e41c1317811f13178106, 0x2513bbc19cf2440129d6620129d6607],
  #[0x2513bbc1ce07a071431f0d61431f0bd, 0x2513bbc1b5b33681349fcfd1349fce4, 0x2513bbc1a0215fa123fd514123fd4fb, 0x23e80111b913ac01320ec641320ec4b, 0x19665801a9fd34912f9ffd312f9ffba, 0x2513bbc173fa0ba10815c0810815bef, 0x2513bbc1769ccb61074fc931074fc7a, 0x2513bbc1716614c10282bb410282b9b, 0x2513bbc172ef81d0f96c0700f96c057, 0x2513bbc16fb28731007dd371007dd1e, 0x24cbb0a17a2411a1078c8111078c7f8, 0x2513bbc16880f820f5c4d760f5c4d5d, 0x2513bbc16fd5c770ff4afee0ff4afd5, 0x2513bbc166ebc790f921f780f921f5f, 0x2513bbc16e5fc7b0fac71680fac714f, 0x23e8011167ba4bc0f3b3c720f3b3c59],
  #[0x210b5bb1717a1121068308c10683073, 0x24cbb0a16f92edb0fe9de010fe9dde8]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 66 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 2 = true := by decide +kernel
private theorem tested : checkRange 0 test 66 = true :=
  (checked_append 0 test 32 34 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 18 part32 (checked_append 48 test 16 2 part48 part64)))

theorem physical : PhysicalRow 66 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 66 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 66 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row66

namespace Row67

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc00d668cd009c9818009c97ff, 0x2513bbc007598930073e0ef0073e0d6, 0x2513bbc02d2bacf0172e5f80172e5df, 0x2513bbc0188fef3013209a101320988, 0x2513bbc00f566fa009c9818009c97ff, 0x2513bbc019e146f0101683c01016823, 0x2513bbc0369ec79018d88d1018d88b8, 0x24cbb0a044ce36901ed899a01ed8981, 0x2513bbc00b5315200a9ff3400a9ff1b, 0x2513bbc02dfc3b90181b3350181b31c, 0x2513bbc01ceaa0a0101683c01016823, 0x2513bbc02c86758017ced4e017ced35, 0x24cbb0a06cccf990315da6e0315da55, 0x2513bbc1947a7c4131bce81131bce68, 0x2513bbc17f1a2b41274d0d21274d0b9, 0x2513bbc1752d620133f41c8133f41af],
  #[0x2513bbc185a08ba131f16a3131f168a, 0x2513bbc172aea9a129806d8129806bf, 0x2513bbc17df8a2a11dfb01511dfaffc, 0x24cbb0a1839397211d4566711d4564e, 0x2513bbc18983edf117236561172363d, 0x2513bbc18a20581125fafb9125fafa0, 0x2513bbc187192b812643ab712643a9e, 0x23e80111758a64b121ceea4121cee8b, 0x2513bbc162d1554102bd0de102bd0c5, 0x2513bbc15549ec10ffed75c0ffed743, 0x2513bbc15356770103dbbbb103dbba2, 0x2513bbc161b2ff0105da9a2105da989, 0x2513bbc05364b20025161870251616e, 0x2513bbc05593b0c0291fa6a0291fa51, 0x2513bbc02bc46690165851901658500, 0x2513bbc053161ac026b49ef026b49d6],
  #[0x2513bbc06e4aae90326ba3c0326ba23, 0x2513bbc039b01f301db423001db4217, 0x2513bbc06c6f774033778bf033778a6, 0x2513bbc07dfb06403a5468d03a54674, 0x2513bbc06232d9d0315928103159268, 0x2513bbc0882d18c03d8f62103d8f608, 0x2513bbc0898b098041676c5041676ac, 0x2513bbc1b9bcaea12cbf3d512cbf3bc, 0x2513bbc1a1e79331211b6591211b640, 0x2513bbc1bc0f85512ba017f12ba0166, 0x2513bbc1abb419012c28db012c28d97, 0x2513bbc1c5b9a11137254331372541a, 0x2513bbc1af9762e122be294122be27b, 0x24cbb0a1a1573b9121fb2e8121fb2cf, 0x2513bbc1bb2208a12995c9212995c79, 0x2513bbc1a0e6c251233a4dc1233a4c3],
  #[0x2513bbc1d26155313d109e613d109cd, 0x2513bbc1b9cb0be12ddb90a12ddb8f1, 0x2513bbc1a33e79711baa8f211baa8d9, 0x23e80111bc7d51312ad24e612ad24cd, 0x19665801ad79ee812a003ff12a003e6, 0x2513bbc175530a0111938de111938c5, 0x2513bbc176b464410fe5fa810fe5f8f, 0x2513bbc170ebe6110bc48db10bc48c2, 0x2513bbc1733658c1025d67a1025d661, 0x2513bbc17471b1b10a581f610a581dd, 0x24cbb0a1778d0881107ce681107ce4f, 0x2513bbc16fe63650ff256f10ff256d8, 0x2513bbc1752319f10907e0f10907df6, 0x2513bbc16af2c2b10268bc510268bac, 0x2513bbc171170101034d5c21034d5a9, 0x23e8011170950530fe0df690fe0df50],
  #[0x210b5bb178851d31106cf091106cef0, 0x24cbb0a16efb1b7107105cf107105b6, 0x2513bbc0520882223b37e2223b37e09]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 67 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 3 = true := by decide +kernel
private theorem tested : checkRange 0 test 67 = true :=
  (checked_append 0 test 32 35 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 19 part32 (checked_append 48 test 16 3 part48 part64)))

theorem physical : PhysicalRow 67 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 67 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 67 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row67

namespace Row68

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0261ad7c010e3b6c010e3b53, 0x2513bbc0164dcd800accbf100accbd8, 0x2513bbc0103ee48007e54c8007e54af, 0x2513bbc00be865f0089d3ef0089d3d6, 0x2513bbc00cfea430063d9d50063d9bc, 0x2513bbc0303b40e0159b5410159b528, 0x2513bbc01a2cd3f00bd1a7f00bd1a66, 0x24cbb0a029bbb710130a8e30130a8ca, 0x2513bbc016508b400a215a700a2158e, 0x2513bbc011e3a2a008368f7008368de, 0x2513bbc0000003e0000000d00000000, 0x2513bbc01048950007e54c9007e54b0, 0x24cbb0a050432cc0239248102392468, 0x2513bbc1bba9dcc14033dcb14033db2, 0x2513bbc19c2ad87132c0603132c05ea, 0x2513bbc1921080413f2414313f2412a],
  #[0x2513bbc1a7f638b13eb41b213eb4199, 0x2513bbc18724fc2132e6345132e632c, 0x2513bbc19a7374e12980d9512980d7c, 0x24cbb0a1a033fb6128d6af2128d6ad9, 0x2513bbc1ac489b1124749cb124749b2, 0x2513bbc1ad6a36b13336f1913336f00, 0x2513bbc1aa13adb1339aa101339a9f7, 0x23e801118d8f23a12c1decd12c1deb4, 0x2513bbc171c27a60fd871150fd870fc, 0x2513bbc164e238c0fb3a56e0fb3a555, 0x2513bbc164009d21003f6a81003f68f, 0x2513bbc171adf84101b70a6101b708d, 0x2513bbc01f9850e0138bacd0138bab4, 0x2513bbc0245194b01ae7cf501ae7cdc, 0x2513bbc011b43dc012858db012858c2, 0x2513bbc01f993010171ea5b0171ea42],
  #[0x2513bbc03bd3bed02085bde02085bc5, 0x2513bbc013b0f4a016fad1b016fad02, 0x2513bbc03e2f3970245068102450668, 0x2513bbc04a18d5002793cfc02793ce3, 0x2513bbc03279fd0023910d7023910be, 0x2513bbc056193bc02a7a94802a7a92f, 0x2513bbc0590e691030012bf030012a6, 0x2513bbc1ae18404127223cf127223b6, 0x2513bbc195ddbd611ad230a11ad22f1, 0x2513bbc1af08b331270b39f1270b386, 0x2513bbc19ef54941270041f12700406, 0x2513bbc1ba209ad130a5878130a585f, 0x2513bbc1a36f51d11d8310411d830eb, 0x24cbb0a195af66211b1164f11b11636, 0x2513bbc1adffc68126ae248126ae22f, 0x2513bbc192eca8b11fb66dd11fb66c4],
  #[0x2513bbc1c554f95138a5e4e138a5e35, 0x2513bbc1ace24ea129ca832129ca819, 0x2513bbc19552cc8119d7833119d781a, 0x23e80111aeb30e91277639f12776386, 0x19665801a098a5f1249c5981249c57f, 0x2513bbc17cfb00910ff4fef10ff4fd6, 0x2513bbc17f6880e10e9b75e10e9b745, 0x2513bbc17ef0f4410c00bb710c00b9e, 0x2513bbc181211f8102940f2102940d9, 0x2513bbc176b140f107e1e35107e1e1c, 0x24cbb0a187d8fe8110b4b13110b4afa, 0x2513bbc16eec2a90fc49b8c0fc49b73, 0x2513bbc176e48bf106597ab10659792, 0x2513bbc17108b6610151ee710151ece, 0x2513bbc177d305d10210c5a10210c41, 0x23e801116e5fc7b0fac71680fac714f],
  #[0x210b5bb174453c310c8f87810c8f85f, 0x24cbb0a17ca8371107904771079045e, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc064da1f523ab57a923ab5790]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 68 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 4 = true := by decide +kernel
private theorem tested : checkRange 0 test 68 = true :=
  (checked_append 0 test 32 36 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 20 part32 (checked_append 48 test 16 4 part48 part64)))

theorem physical : PhysicalRow 68 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 68 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 68 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row68

namespace Row69

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc04088dad01cbfbd701cbfbbe, 0x2513bbc031707a401600db001600d97, 0x2513bbc00d668cd009c9818009c97ff, 0x2513bbc0247c90f013a8044013a802b, 0x2513bbc02855431011eb80c011eb7f3, 0x2513bbc04ac1b6e022296b80222969f, 0x2513bbc001533af00139308001392ef, 0x24cbb0a00dfd1870063d9d50063d9bc, 0x2513bbc02fe7d830161a9510161a938, 0x2513bbc00be8aac008fee7e008fee65, 0x2513bbc01a6b05900c9e24700c9e22e, 0x2513bbc00e3136900a9964b00a99632, 0x24cbb0a035b4a5d018c6a9b018c6a82, 0x2513bbc1ad05d4e133f4842133f4829, 0x2513bbc1904219412814efc12814ee3, 0x2513bbc1884e5c0134bbc11134bbbf8],
  #[0x2513bbc19b21c2f1343fde71343fdce, 0x2513bbc17eb4c1d12a4dde512a4ddcc, 0x2513bbc18ce061a11f9023011f90217, 0x24cbb0a1936a9e811ed7d5711ed7d3e, 0x2513bbc19b7026c118acb03118acaea, 0x2513bbc19ebf127126bc02b126bc012, 0x2513bbc19b288e012892c1b12892c02, 0x23e8011182f71f0121ceea4121cee8b, 0x2513bbc14b4d8e30f17daf10f17dad8, 0x2513bbc13ee4b8a0eef50c30eef50aa, 0x2513bbc13d70b1c0f39e2ea0f39e2d1, 0x2513bbc14aba62e0f5510990f551080, 0x2513bbc0556c023025161870251616e, 0x2513bbc0564fbe0027e249a027e2481, 0x2513bbc02b78873015062960150627d, 0x2513bbc054a49550262743d02627424],
  #[0x2513bbc07064d8d031e54c1031e54a8, 0x2513bbc0396b5c601c4cb0e01c4caf5, 0x2513bbc06e87062032d79b9032d79a0, 0x2513bbc07fe857503943706039436ed, 0x2513bbc062872f502f61b4802f61b2f, 0x2513bbc08bac81d03d8f62103d8f608, 0x2513bbc08bb54a104033ce404033ccb, 0x2513bbc1d1764461395b0dd1395b0c4, 0x2513bbc1bba789112ccfc8912ccfc70, 0x2513bbc1d4ef084138b95d5138b95bc, 0x2513bbc1c3f6c87138de8f6138de8dd, 0x2513bbc1dddd13e1433f37f1433f366, 0x2513bbc1c87684e12f6866b12f68652, 0x24cbb0a1badff5912d599c312d599aa, 0x2513bbc1d236409137fd1db137fd1c2, 0x2513bbc1b97fef2130ba93c130ba923],
  #[0x2513bbc1e92411a14aa7cfe14aa7ce5, 0x2513bbc1d0ecb9313b7caad13b7ca94, 0x2513bbc1bb72d3012a65d1012a65cf7, 0x23e80111d4df5af138bbb17138bbafe, 0x19665801c69137f1366e98b1366e972, 0x2513bbc171de3a110736f7710736f5e, 0x2513bbc173452c8105b5c97105b5c7e, 0x2513bbc16f1e8b910214b8d10214b74, 0x2513bbc17049bb30f8dbf070f8dbeee, 0x2513bbc16b323440fedda600fedda47, 0x24cbb0a179e73391079df951079df7c, 0x2513bbc160cde420f3218e10f3218c8, 0x2513bbc16b779870fd9db4f0fd9db36, 0x2513bbc1605d3b50f75e6350f75e61c, 0x2513bbc168601450f8961780f89615f, 0x23e8011161525a20f1c0f390f1c0f20],
  #[0x210b5bb16bcfd7d104071e5104071cc, 0x24cbb0a16aacbaf0fd4d3510fd4d338, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc0563df1723b1da0123b1d9e8, 0x2513bbc05b57c5623afaf7b23afaf62]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 69 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 5 = true := by decide +kernel
private theorem tested : checkRange 0 test 69 = true :=
  (checked_append 0 test 32 37 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 21 part32 (checked_append 48 test 16 5 part48 part64)))

theorem physical : PhysicalRow 69 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 69 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 69 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row69

namespace Row70

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc04285e9701dbc98501dbc96c, 0x2513bbc033b81e201749a1b01749a02, 0x2513bbc00ea2f0600cd55c800cd55af, 0x2513bbc02640cf60162aed00162aeb7, 0x2513bbc0297d7010131615901316140, 0x2513bbc04e11dd9023f155d023f1544, 0x2513bbc0050b6d7005efe25005efe0c, 0x24cbb0a00fdf570008b7129008b7110, 0x2513bbc031d40f8017bf1a9017bf190, 0x2513bbc00f3c4a600da728700da726e, 0x2513bbc01b6bcfc00ef4aa900ef4a90, 0x2513bbc0105bbd700e76f8000e76f67, 0x24cbb0a0387eae701ae423601ae421d, 0x2513bbc18f1ff8313981a6d13981a54, 0x2513bbc178be9d612ff578112ff5768, 0x2513bbc16d4837d13b7b86213b7b849],
  #[0x2513bbc17e401d413a8ba7713a8ba5e, 0x2513bbc16ac01601328f9101328f8f7, 0x2513bbc178b47fb127553c1127553a8, 0x24cbb0a17f1a2b41274d0d21274d0b9, 0x2513bbc18699c351206229912062280, 0x2513bbc1857624812dd1b1812dd1aff, 0x2513bbc1821ac2312ebffb612ebff9d, 0x23e801117003a4b12a0a26212a0a249, 0x2513bbc1563e8ad0fc2bcbf0fc2bca6, 0x2513bbc1498160d0f7fcb0d0f7fcaf4, 0x2513bbc14719edd0fd196a60fd1968d, 0x2513bbc154a9122100758d5100758bc, 0x2513bbc03750ab4017ca759017ca740, 0x2513bbc038d698101a9266e01a92655, 0x2513bbc00ef8b0c007dbd7e007dbd65, 0x2513bbc0370d576018e55a3018e558a],
  #[0x2513bbc053172ac024ac110024ac0f7, 0x2513bbc01cb39c300e982f500e982dc, 0x2513bbc050e1440024ed48f024ed476, 0x2513bbc062a75f102c7128e02c71275, 0x2513bbc046225a70228a44a0228a431, 0x2513bbc06d7dd47030188f4030188db, 0x2513bbc06ea5ed603312606033125ed, 0x2513bbc1c5e83f012c80bf412c80bdb, 0x2513bbc1b0138321206878012068767, 0x2513bbc1ca0bc0d12b2954612b2952d, 0x2513bbc1b9bcaea12cbf3d512cbf3bc, 0x2513bbc1d3907a1137638ec137638d3, 0x2513bbc1bc056c2121ebc7c121ebc63, 0x24cbb0a1af4676112192d2412192d0b, 0x2513bbc1c691b9e129af3b3129af39a, 0x2513bbc1af34d5a1238b5451238b52c],
  #[0x2513bbc1dfe858913dd0ae313dd0aca, 0x2513bbc1c62e42512e40ef312e40eda, 0x2513bbc1af694f011badde511baddcc, 0x23e80111ca2ffc412ac3dd712ac3dbe, 0x19665801bc2ae0e12a2354212a23529, 0x2513bbc17460a7410c4110b10c410f2, 0x2513bbc1749eba4109ae7bf109ae7a6, 0x2513bbc16efb1b7107105cf107105b6, 0x2513bbc16ffc0350fd103950fd1037c, 0x2513bbc1715b0e81048fa5e1048fa45, 0x24cbb0a1772026a10be3b2010be3b07, 0x2513bbc169dbcb70f7ebcb30f7ebc9a, 0x2513bbc1722683c102cbe7d102cbe64, 0x2513bbc165d072a0fc4f0480fc4f02f, 0x2513bbc16c2a6b50fc62f290fc62f10, 0x23e801116b5bb170f7bdc410f7bdc28],
  #[0x210b5bb1759f720109d7b72109d7b59, 0x24cbb0a16ae19ab10146d6310146d4a, 0x2513bbc0850670223996a02239969e9, 0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc07d364b3239e4967239e494e, 0x2513bbc0563223d23b1db3223b1db19]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 70 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 6 = true := by decide +kernel
private theorem tested : checkRange 0 test 70 = true :=
  (checked_append 0 test 32 38 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 22 part32 (checked_append 48 test 16 6 part48 part64)))

theorem physical : PhysicalRow 70 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 70 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 70 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row70

namespace Row71

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc295eac1d19f87e3419f87e1b, 0x2513bbc297268f619a4f0d019a4f0b7, 0x2513bbc28c93e1d188b4474188b445b, 0x2513bbc2927570e1930275f19302746, 0x2513bbc294d97a9197d021f197d0206, 0x2513bbc298bc44a1a13faed1a13fad4, 0x2513bbc291b684c190ab4fb190ab4e2, 0x24cbb0a2932a96f18b8691118b868f8, 0x2513bbc299fe02c19fe652a19fe6511, 0x2513bbc29747f511907d2a21907d289, 0x2513bbc296734821983b7bd1983b7a4, 0x2513bbc2925303718c03f7d18c03f64, 0x24cbb0a286bcb1217b2f11a17b2f101, 0x2513bbc107e0f2309ece90709ece8ee, 0x2513bbc0f4157be096ae29a096ae281, 0x2513bbc0edfe2220960215109602138],
  #[0x2513bbc1098e1570a5442210a544208, 0x2513bbc0ec30ad1098cde1a098cde01, 0x2513bbc0e7cd9900918ffac0918ff93, 0x24cbb0a104ff29b0a1d81ca0a1d81b1, 0x2513bbc0ee8707308f8974a08f89731, 0x2513bbc0efac18a08f43cfc08f43ce3, 0x2513bbc0f2a25ed095444760954445d, 0x23e80110d89f73b0875e10d0875e0f4, 0x2513bbc0a39447e05638d7905638d60, 0x2513bbc0b78bbe00623aa250623aa0c, 0x2513bbc092fc74804e35e8904e35e70, 0x2513bbc07e3515c04221c4c04221c33, 0x2513bbc07738c900aba4f8a0aba4f71, 0x2513bbc07fdc62f0b2ebf610b2ebf48, 0x2513bbc07e276f30afac7620afac749, 0x2513bbc086ff4710acb4dd70acb4dbe],
  #[0x2513bbc072b473d0b167e510b167e38, 0x2513bbc068ca95a0b30550b0b3054f2, 0x2513bbc05ba8fcc0b3bee240b3bee0b, 0x2513bbc085f0ad50b0afc840b0afc6b, 0x2513bbc073acd4e0b5318fa0b5318e1, 0x2513bbc06e97c6d0ade0e3a0ade0e21, 0x2513bbc073320b90b2bda2a0b2bda11, 0x2513bbc0fecd46b0b760d140b760cfb, 0x2513bbc0f799a120adde6960adde67d, 0x2513bbc1159d1270c171e7f0c171e66, 0x2513bbc0f82d7300b4af51b0b4af502, 0x2513bbc102736d80b5655420b565529, 0x2513bbc107258280bb59d820bb59d69, 0x24cbb0a0eceb7fe0a96d6140a96d5fb, 0x2513bbc10ecd7e10c92194f0c921936, 0x2513bbc1027ab3c0bd60ce90bd60cd0],
  #[0x2513bbc114178980c5c74bb0c5c74a2, 0x2513bbc103bc6c90c1115d70c1115be, 0x2513bbc10f1ec9b0cb5c4cd0cb5c4b4, 0x23e80111192308c0c98079c0c980783, 0x19665801000a40d0b6750940b67507b, 0x2513bbc057ebb4f02d2aba702d2ab8e, 0x2513bbc0349d7a101bb0b7f01bb0b66, 0x2513bbc066f8166037305a60373058d, 0x2513bbc05052aa602a2f9f702a2f9de, 0x2513bbc03d4a3200205377a02053761, 0x24cbb0a0748af3903bb629703bb627e, 0x2513bbc00a0eecc0070e3250070e30c, 0x2513bbc031cb38701977a3501977a1c, 0x2513bbc02b456a001a706b601a7069d, 0x2513bbc0159e21100e2149900e21480, 0x23e801102523165013b59ac013b5993],
  #[0x210b5bb024732ba0131224e01312235, 0x24cbb0a03ba41330233547b02335462, 0x2513bbc1823095e127298f3127298da, 0x2513bbc19d037601293fa4e1293fa35, 0x2513bbc18b9c2ed12e69a7912e69a60, 0x2513bbc18a994c51371156913711550, 0x2513bbc1a9cff921390279213902779]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 71 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 7 = true := by decide +kernel
private theorem tested : checkRange 0 test 71 = true :=
  (checked_append 0 test 32 39 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 23 part32 (checked_append 48 test 16 7 part48 part64)))

theorem physical : PhysicalRow 71 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 71 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 71 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row71

theorem rows59To72 : RowRange 59 13 :=
  (join_rows 59 8 5 (join_rows 59 4 4 (join_rows 59 2 2 (join_rows 59 1 1 (singleton_row 59 Row59.physical) (singleton_row 60 Row60.physical)) (join_rows 61 1 1 (singleton_row 61 Row61.physical) (singleton_row 62 Row62.physical))) (join_rows 63 2 2 (join_rows 63 1 1 (singleton_row 63 Row63.physical) (singleton_row 64 Row64.physical)) (join_rows 65 1 1 (singleton_row 65 Row65.physical) (singleton_row 66 Row66.physical)))) (join_rows 67 4 1 (join_rows 67 2 2 (join_rows 67 1 1 (singleton_row 67 Row67.physical) (singleton_row 68 Row68.physical)) (join_rows 69 1 1 (singleton_row 69 Row69.physical) (singleton_row 70 Row70.physical))) (singleton_row 71 Row71.physical)))

#print axioms rows59To72
run_cmd do
  for n in #[``Row59.physical, ``Row60.physical, ``Row61.physical, ``Row62.physical, ``Row63.physical, ``Row64.physical, ``Row65.physical, ``Row66.physical, ``Row67.physical, ``Row68.physical, ``Row69.physical, ``Row70.physical, ``Row71.physical] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
