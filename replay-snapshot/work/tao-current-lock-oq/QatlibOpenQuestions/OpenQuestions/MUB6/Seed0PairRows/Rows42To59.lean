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

namespace Row42

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc028156b10181b3360181b31d, 0x2513bbc03a3ede80254b38b0254b372, 0x2513bbc02c2666d01f11e2401f11e0b, 0x2513bbc02332466016cfe6d016cfe54, 0x2513bbc036e1a1f0217b0ce0217b0b5, 0x2513bbc030f367601f708fe01f708e5, 0x2513bbc011e71c400c7983e00c79825, 0x24cbb0a024a7dda019dd0c7019dd0ae, 0x2513bbc014138ec00e1b3f100e1b3d8, 0x2513bbc02aef13401c9277e01c92765, 0x2513bbc016aaaec00fbb30800fbb2ef, 0x2513bbc030f7053022532750225325c, 0x24cbb0a02e213b701c7ce5e01c7ce45, 0x2513bbc08d70cfa0495a8cd0495a8b4, 0x2513bbc0bc19b5a06228c7506228c5c, 0x2513bbc09c5ea93050f9a45050f9a2c],
  #[0x2513bbc098c6ed504fa9db804fa9d9f, 0x2513bbc0c674b99068b5b4e068b5b35, 0x2513bbc0dbd3b39074d1bfe074d1be5, 0x24cbb0a0ce9d29b06cccece06ccceb5, 0x2513bbc0d914f0107362b0707362aee, 0x2513bbc0b01f49205bbf6c005bbf6a7, 0x2513bbc0bafe898062a4456062a443d, 0x23e80110d261ab906ec2c2206ec2c09, 0x2513bbc140e60bc0dd8826d0dd88254, 0x2513bbc14e81e840eaef95e0eaef945, 0x2513bbc14ddbedb0eab1e3d0eab1e24, 0x2513bbc13ff57510dc909250dc9090c, 0x2513bbc25a8b9af14851bf114851bd8, 0x2513bbc2654c9271539a01b1539a002, 0x2513bbc239e7e7f13418ea913418e90, 0x2513bbc25734540146f88c1146f88a8],
  #[0x2513bbc255b469b148383ea148383d1, 0x2513bbc24f2c2821456884f14568836, 0x2513bbc26a03aed15b4207c15b42063, 0x2513bbc266e949a156741ff156741e6, 0x2513bbc2598c0e714dc105814dc103f, 0x2513bbc2709770b15cb7cce15cb7cb5, 0x2513bbc277a741a167531271675310e, 0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc0520882223b37e2223b37e09]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 42 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 10 = true := by decide +kernel
private theorem tested : checkRange 0 test 42 = true :=
  (checked_append 0 test 16 26 part0 (checked_append 16 test 16 10 part16 part32))

theorem physical : PhysicalRow 42 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 42 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 42 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row42

namespace Row43

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc024f192501910d9001910d77, 0x2513bbc036e6711026735de026735c5, 0x2513bbc032f391e0231e8480231e82f, 0x2513bbc031ba31101e415da01e415c1, 0x2513bbc0316a37e0210b6e00210b6c7, 0x2513bbc0304a04b021b00f4021b00db, 0x2513bbc01b4aeda0116e5600116e547, 0x24cbb0a02a9b0a901d7496801d7494f, 0x2513bbc01f1ac2b01477ac401477aab, 0x2513bbc03a00799024037870240376e, 0x2513bbc01fe1cea014d50ee014d50d5, 0x2513bbc039ba26c0271a5450271a52c, 0x24cbb0a03d0dc780233294b02332932, 0x2513bbc098c6ed504fa9db804fa9d9f, 0x2513bbc0c6117bb0682ab530682ab3a, 0x2513bbc0a74899d0579da640579da4b],
  #[0x2513bbc0a25b775055b923c055b9223, 0x2513bbc0ced66e906ea663a06ea6621, 0x2513bbc0e4d17b807a9ebf007a9ebd7, 0x24cbb0a0d70455d072147250721470c, 0x2513bbc0e3a35d40796439207964379, 0x2513bbc0bc19b5a06228c7506228c5c, 0x2513bbc0c55e36b068dae91068dae78, 0x23e80110dd01ba30751f98d0751f974, 0x2513bbc129ad2880d8ae4230d8ae40a, 0x2513bbc136b4c330e605d740e605d5b, 0x2513bbc136157960e50aa680e50aa4f, 0x2513bbc128b10040d6fab3b0d6fab22, 0x2513bbc26853ff415526e5215526e39, 0x2513bbc272c1a0615f9137415f9135b, 0x2513bbc24aa3271141214551412143c, 0x2513bbc266a8d69154120831541206a],
  #[0x2513bbc263a39ff15560f6f15560f56, 0x2513bbc25d244f21516803115168018, 0x2513bbc274d829e166f6bda166f6bc1, 0x2513bbc274ecb06163510331635101a, 0x2513bbc26826dee15a38aae15a38a95, 0x2513bbc27c0faeb1696458e16964575, 0x2513bbc282e13cf173226771732265e, 0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc0618086323acf58423acf56b, 0x2513bbc0618086323acf58423acf56b, 0x2513bbc04abdbc423b6349d23b63484]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 43 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 11 = true := by decide +kernel
private theorem tested : checkRange 0 test 43 = true :=
  (checked_append 0 test 16 27 part0 (checked_append 16 test 16 11 part16 part32))

theorem physical : PhysicalRow 43 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 43 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 43 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row43

namespace Row44

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc008de3370063d9d50063d9bc, 0x2513bbc01b18d5d013517fb013517e2, 0x2513bbc0259ff16016220cd016220b4, 0x2513bbc032ff3aa019dd0c7019dd0ae, 0x2513bbc014df71c00e2149b00e21482, 0x2513bbc01422f3e00e1a74a00e1a731, 0x2513bbc018af12800c7983f00c79826, 0x24cbb0a0191560600e7c3e600e7c3cd, 0x2513bbc0190091100c7983e00c79825, 0x2513bbc02ff32bc018b8291018b8278, 0x2513bbc018ec34300c7983e00c79825, 0x2513bbc02a8cb57018b8291018b8278, 0x24cbb0a03917b6701ccef7601ccef5d, 0x2513bbc0a6b954f055d9b01055d9ae8, 0x2513bbc0d3f100506e70fb906e70fa0, 0x2513bbc0b0b728c05ba325805ba323f],
  #[0x2513bbc0b0f804005b451b605b4519d, 0x2513bbc0d975533072d948d072d9474, 0x2513bbc0eda8a1707ecaaf507ecaadc, 0x24cbb0a0ea8bc6307a4b38807a4b36f, 0x2513bbc0f057bd107fa7ea707fa7e8e, 0x2513bbc0c9192ee068c8e87068c8e6e, 0x2513bbc0cdb54ab06ca3b4906ca3b30, 0x23e80110e4a67080796c2e40796c2cb, 0x2513bbc13d74ed00d728a400d728a27, 0x2513bbc14ca9ce10e5eaa310e5eaa18, 0x2513bbc14b103da0e44f65b0e44f642, 0x2513bbc13b1ebd50d4e226b0d4e2252, 0x2513bbc2763c43415f7af6115f7af48, 0x2513bbc27bc374016a31fdf16a31fc6, 0x2513bbc25b51bf314ba4bbf14ba4ba6, 0x2513bbc271f488f15e4818915e48170],
  #[0x2513bbc271efe5615f3e9c315f3e9aa, 0x2513bbc26d603ad15ca697315ca695a, 0x2513bbc2820e470171fe600171fe5e7, 0x2513bbc27a805c016cc87ef16cc87d6, 0x2513bbc2726b156164a1983164a196a, 0x2513bbc285d1845173558a017355887, 0x2513bbc2875edbf17d4264517d4262c, 0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc0520882223b37e2223b37e09, 0x2513bbc06952bab23a92a5923a92a40, 0x2513bbc0696f99323a926c323a926aa]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 44 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 12 = true := by decide +kernel
private theorem tested : checkRange 0 test 44 = true :=
  (checked_append 0 test 16 28 part0 (checked_append 16 test 16 12 part16 part32))

theorem physical : PhysicalRow 44 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 44 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 44 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row44

namespace Row45

noncomputable def bounds : Array (Array Nat) := #[
  #[0x24cbb0a01be075a0107342c01073413, 0x24cbb0a025302ba01977a3601977a1d, 0x24cbb0a038ed28b020d47c4020d47ab, 0x24cbb0a049b88d8026491da026491c1, 0x24cbb0a01c15c12012ebc45012ebc2c, 0x24cbb0a023f1583016cfe6d016cfe54, 0x24cbb0a0316f37901910d9001910d77, 0x2483a580302f54801a706b701a7069e, 0x24cbb0a0328942f019b47cb019b47b2, 0x24cbb0a047f35cd025c0ee0025c0ec7, 0x24cbb0a03221bed01999f9101999f78, 0x24cbb0a03ed678a023bb47d023bb464, 0x2483a5804fcccbf02934af902934ae0, 0x24cbb0a0bc823610622137006221357, 0x24cbb0a0e78032107a6c82207a6c809, 0x24cbb0a0c94fd2f0690d8f90690d8e0],
  #[0x24cbb0a0c7012560681e4320681e419, 0x24cbb0a0f05869f08071a17080719fe, 0x24cbb0a1040e7dc08c4d2bc08c4d2a3, 0x2483a580fa2afbe0858a61c0858a603, 0x24cbb0a102a2c0508b904b708b9049e, 0x24cbb0a0dcbe00507449b3207449b19, 0x24cbb0a0e697d3607a9c72b07a9c712, 0x239ff5f0fbc7f00086a6bdd086a6bc4, 0x24cbb0a14bd637a0e890d7d0e890d64, 0x24cbb0a1584c1aa0f6696e00f6696c7, 0x24cbb0a15789a160f4aad760f4aad5d, 0x24cbb0a14a82c320e61ecb80e61ec9f, 0x24cbb0a2764953315ecddab15ecdd92, 0x24cbb0a27f0ea5716a4837d16a48364, 0x24cbb0a25b6825514b20bef14b20bd6, 0x24cbb0a275c2a3515e2d20515e2d1ec],
  #[0x24cbb0a2721083715e8e73f15e8e726, 0x24cbb0a26bba17415c6a19115c6a178, 0x24cbb0a2805dccf171b7381171b7368, 0x24cbb0a2817ee6716cfc21716cfc1fe, 0x24cbb0a2761c2b8164c6b0a164c6af1, 0x24cbb0a287d5faa1730125b17301242, 0x24cbb0a28c9b17a17dc769017dc7677, 0x24cbb0a072dd18823a43fe423a43fcb, 0x24cbb0a0563223c23b1db3123b1db18, 0x24cbb0a087bf7792397c1152397c0fc, 0x24cbb0a072a811d23a4470f23a446f6, 0x24cbb0a0662393823aac7b623aac79d, 0x24cbb0a0578a17c23b14f8823b14f6f]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 45 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 13 = true := by decide +kernel
private theorem tested : checkRange 0 test 45 = true :=
  (checked_append 0 test 16 29 part0 (checked_append 16 test 16 13 part16 part32))

theorem physical : PhysicalRow 45 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 45 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 45 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row45

namespace Row46

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc033029b101bd8af401bd8adb, 0x2513bbc03eea02c025dc974025dc95b, 0x2513bbc0289811701bd8af401bd8adb, 0x2513bbc01422f3e00e1a74a00e1a731, 0x2513bbc03ef22fb02442c7b02442c62, 0x2513bbc0354d5c801f9e87a01f9e861, 0x2513bbc0188bdf500dc3c8400dc3c6b, 0x24cbb0a02566fb9018a7409018a73f0, 0x2513bbc0188bdf500dc3c8400dc3c6b, 0x2513bbc01c409d9014893d2014893b9, 0x2513bbc019ce0f000f2d72800f2d70f, 0x2513bbc0297237c01d6c4cd01d6c4b4, 0x24cbb0a01df23ae0144bae10144bac8, 0x2513bbc074522f003c039a903c03990, 0x2513bbc0a46a5f5054f131f054f1306, 0x2513bbc0803ef8a0425ea660425ea4d],
  #[0x2513bbc07e9227004186cad04186c94, 0x2513bbc0aae7ca7059ae247059ae22e, 0x2513bbc0bfc6a35065c55fa065c55e1, 0x24cbb0a0bab588e0605289e06052885, 0x2513bbc0c1caad10662ddf10662ddd8, 0x2513bbc099230c204f3a8a804f3a88f, 0x2513bbc09d6c2540536e38b0536e372, 0x23e80110b740f280605b3550605b33c, 0x2513bbc1300de160c8e829a0c8e8281, 0x2513bbc141509a20d7cfb5e0d7cfb45, 0x2513bbc1402737c0d7bc8d70d7bc8be, 0x2513bbc12e5ef100c826cdd0c826cc4, 0x2513bbc25599ba7147d574c147d5733, 0x2513bbc25be3c031523ffa41523ff8b, 0x2513bbc2343638c1338c4921338c479, 0x2513bbc24e5512a146277ed146277d4],
  #[0x2513bbc250072b51479da0c1479d9f3, 0x2513bbc24ba90b914463eb014463e97, 0x2513bbc2670577d15a2367315a2365a, 0x2513bbc25917e3a15515807155157ee, 0x2513bbc24f8777914c69e0914c69df0, 0x2513bbc2698cf1015bcb89d15bcb884, 0x2513bbc26c109c91656db751656db5c, 0x2513bbc0616ba3123acf7e823acf7cf, 0x2513bbc090f416f239150ae23915095, 0x2513bbc05b57c5623afaf7b23afaf62, 0x2513bbc06ea749923a671ad23a67194, 0x2513bbc08eb28bf2392ed552392ed3c, 0x2513bbc06ea749923a671ad23a67194, 0x24cbb0a0b2365ab237744dd237744c4]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 46 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 14 = true := by decide +kernel
private theorem tested : checkRange 0 test 46 = true :=
  (checked_append 0 test 16 30 part0 (checked_append 16 test 16 14 part16 part32))

theorem physical : PhysicalRow 46 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 46 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 46 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row46

namespace Row47

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc033d606f01a40b7701a40b5e, 0x2513bbc0431df4f0248193f02481926, 0x2513bbc02596402016c8115016c80fc, 0x2513bbc00a0eecb0070e3240070e30b, 0x2513bbc04154d5402264505022644ec, 0x2513bbc036c5a8c01d4417801d4415f, 0x2513bbc018b5b5000c6bd7100c6bd58, 0x24cbb0a026c28da015df8c7015df8ae, 0x2513bbc018d7c6500c7983e00c79825, 0x2513bbc015d610f00ee5a6100ee5a48, 0x2513bbc018d96f500ca222d00ca2214, 0x2513bbc025c46ec018315ae01831595, 0x24cbb0a011f976600c7983f00c79826, 0x2513bbc07768fd303d4f4a203d4f489, 0x2513bbc0a70f60d0562aee80562aecf, 0x2513bbc0842bdfe043c5c01043c5be8],
  #[0x2513bbc0836f7d0043604b80436049f, 0x2513bbc0b0e976505c0096305c0094a, 0x2513bbc0c6532cc0681a52e0681a515, 0x24cbb0a0bdcd29506235f2006235f07, 0x2513bbc0c5513a10679a7860679a76d, 0x2513bbc09a2a72504fde1b704fde19e, 0x2513bbc0a42a56f055a8053055a803a, 0x23e80110bb8dff6061ee2ed061ee2d4, 0x2513bbc14a5dcd30db767a80db7678f, 0x2513bbc1591f7790e8ef5b20e8ef599, 0x2513bbc158a9d030e90a0df0e90a0c6, 0x2513bbc149a231a0dad24940dad247b, 0x2513bbc2587a634143a1df1143a1dd8, 0x2513bbc261e18d914f75cd814f75cbf, 0x2513bbc237eb71312fbc4fb12fbc4e2, 0x2513bbc253874d514267eec14267ed3],
  #[0x2513bbc254a011914425804144257eb, 0x2513bbc24f0240f141d58c4141d58ab, 0x2513bbc26a9ac5b1580acb91580aca0, 0x2513bbc261e10b6152058cb152058b2, 0x2513bbc256c5e4314a46d3914a46d20, 0x2513bbc26ec98ed1588c7f81588c7df, 0x2513bbc27428222163aa230163aa217, 0x2513bbc075b89cd23a2a1a123a2a188, 0x2513bbc06ea749c23a671ad23a67194, 0x2513bbc052215a123b37bbe23b37ba5, 0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc080e6ae5239c18ed239c18d4, 0x2513bbc0696f99223a926c323a926aa, 0x24cbb0a0885fcbb23973e9123973e78, 0x2513bbc0618086223acf58423acf56b]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 47 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 15 = true := by decide +kernel
private theorem tested : checkRange 0 test 47 = true :=
  (checked_append 0 test 16 31 part0 (checked_append 16 test 16 15 part16 part32))

theorem physical : PhysicalRow 47 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 47 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 47 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row47

namespace Row48

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc04692e4e027dde06027ddded, 0x2513bbc05358ce1032dfa8e032dfa75, 0x2513bbc03c6cb2e027e841a027e8401, 0x2513bbc0260e6df01a40b7701a40b5e, 0x2513bbc051fe3220300172903001710, 0x2513bbc04b16f5702d5a81a02d5a801, 0x2513bbc029171aa0188b51a0188b501, 0x24cbb0a0373ae6a0246cecc0246ceb3, 0x2513bbc02b456a201a706b701a7069e, 0x2513bbc02f05933021e6d5f021e6d46, 0x2513bbc02c3e21101b4a40901b4a3f0, 0x2513bbc03d0cee402a2f9f602a2f9dd, 0x24cbb0a02a136e401da897101da8958, 0x2513bbc068be8fc036dfd00036dfce7, 0x2513bbc09856c1004f807d604f807bd, 0x2513bbc0779fc9c03ef428703ef426e],
  #[0x2513bbc072a31e203d2f4fa03d2f4e1, 0x2513bbc0a16b55d056311c7056311ae, 0x2513bbc0b834519062331240623310b, 0x24cbb0a0aad219a059878c2059878a9, 0x2513bbc0b7bd21d060e3fbd060e3fa4, 0x2513bbc08ddbeec04965702049656e9, 0x2513bbc0969596a0504e3540504e33b, 0x23e80110b008c5605c7428f05c74276, 0x2513bbc11db71330cb43fd60cb43fbd, 0x2513bbc12c1b7060d8791000d8790e7, 0x2513bbc12b9e5950d8a010a0d8a00f1, 0x2513bbc11cff6be0caac7ce0caac7b5, 0x2513bbc254e1c78144b1e27144b1e0e, 0x2513bbc25f3a48f14ed7bf214ed7bd9, 0x2513bbc2339a41913083b8813083b6f, 0x2513bbc25075f96143506e9143506d0],
  #[0x2513bbc2503c882145773be145773a5, 0x2513bbc24a157f6140d1083140d106a, 0x2513bbc26612588156e015b156e0142, 0x2513bbc25fd0b26152e9b1c152e9b03, 0x2513bbc2534019f149d8df3149d8dda, 0x2513bbc26b522ab1594fa491594fa30, 0x2513bbc27220da5162c6f75162c6f5c, 0x2513bbc0650273223ab52e023ab52c7, 0x2513bbc08f2366b2392da362392da1d, 0x2513bbc0578a17c23b14f8823b14f6f, 0x2513bbc0563223d23b1db3223b1db19, 0x2513bbc0563223d23b1db3223b1db19, 0x2513bbc087bf7782397c1152397c0fc, 0x24cbb0a0a8f952c237f5375237f535c, 0x2513bbc0662393823aac7b623aac79d, 0x2513bbc071b431a23a4d08723a4d06e]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 48 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem tested : checkRange 0 test 48 = true :=
  (checked_append 0 test 16 32 part0 (checked_append 16 test 16 16 part16 part32))

theorem physical : PhysicalRow 48 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 48 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 48 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row48

namespace Row49

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc02d4ac3301a706b601a7069d, 0x2513bbc03bff22702635e2702635e0e, 0x2513bbc02b9306601ee1a7b01ee1a62, 0x2513bbc01df8f0301417c3201417c19, 0x2513bbc039ecb43022e290e022e28f5, 0x2513bbc0322fc5e01f9e87901f9e860, 0x2513bbc0135244200d01f9100d01f78, 0x24cbb0a0246c878019f5aef019f5ad6, 0x2513bbc014428fd00dc3c8200dc3c69, 0x2513bbc0251e662019b3a06019b39ed, 0x2513bbc015d610f00ee5a6100ee5a48, 0x2513bbc02d40a3d0208142b02081412, 0x24cbb0a028ac115019dd0c7019dd0ae, 0x2513bbc08120f060431b61d0431b604, 0x2513bbc0b03578505bb76f905bb76e0, 0x2513bbc08f4068204a7a30c04a7a2f3],
  #[0x2513bbc08b621ff0490af230490af0a, 0x2513bbc0b903a9a061d3ea3061d3e8a, 0x2513bbc0cddee3106dc368c06dc3673, 0x24cbb0a0c3f0dcd0666b9290666b910, 0x2513bbc0cd7c0ba06cfe6d906cfe6c0, 0x2513bbc0a53758b055b336b055b3352, 0x2513bbc0ad0fea605bf933c05bf9323, 0x23e80110c65a27806859810068597f7, 0x2513bbc133d72820d3d683b0d3d6822, 0x2513bbc142ff0c10e220cd00e220cb7, 0x2513bbc141fb9730e1fe9700e1fe957, 0x2513bbc132775bd0d2ff8a90d2ff890, 0x2513bbc259c84bc148e9254148e923b, 0x2513bbc2622a6cd1538ed211538ed08, 0x2513bbc238845dc134c931e134c9305, 0x2513bbc25599ba7147d574c147d5733],
  #[0x2513bbc254561cf14902f1114902ef8, 0x2513bbc24ef037d145b1d3c145b1d23, 0x2513bbc26a401bd15b8d2a415b8d28b, 0x2513bbc261ed458156d9e32156d9e19, 0x2513bbc2565ec5414e3ab3314e3ab1a, 0x2513bbc26f3aaeb15d5c30415d5c2eb, 0x2513bbc273d1ae81674aa711674aa58, 0x2513bbc0520882223b37e2223b37e09, 0x2513bbc07d364b6239e4967239e494e, 0x2513bbc05b7931f23afabe623afabcd, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc0616ba3123acf7e823acf7cf, 0x2513bbc052215a123b37bbf23b37ba6, 0x24cbb0a07d1dfe0239e4cfe239e4ce5, 0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc0520882223b37e2223b37e09],
  #[0x2513bbc0578a17c23b14f8823b14f6f]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 49 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 1 = true := by decide +kernel
private theorem tested : checkRange 0 test 49 = true :=
  (checked_append 0 test 32 17 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 1 part32 part48))

theorem physical : PhysicalRow 49 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 49 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 49 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row49

namespace Row50

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc03df982e01f2247a01f22461, 0x2513bbc048e325302629d9c02629d83, 0x2513bbc027d7349016220cb016220b2, 0x2513bbc00c738d40063d9d50063d9bc, 0x2513bbc049681e3025a672f025a6716, 0x2513bbc03d3b36d01f6fa1901f6fa00, 0x2513bbc027c113c01417c3201417c19, 0x24cbb0a02fd1ed1018ca818018ca7ff, 0x2513bbc027ecec30144f5760144f55d, 0x2513bbc0177fb2400cf5eef00cf5ed6, 0x2513bbc0271ac92013b59ac013b5993, 0x2513bbc0263a764016220cd016220b4, 0x24cbb0a00d74732008883ba008883a1, 0x2513bbc06dda88b03801d1203801cf9, 0x2513bbc09e390a5050e5176050e515d, 0x2513bbc078b04a503d9898b03d98972],
  #[0x2513bbc0796432503d9babc03d9baa3, 0x2513bbc0a5b771f0557db180557daff, 0x2513bbc0ba0590a0615475206154739, 0x24cbb0a0b7913b805d8b3bf05d8b3a6, 0x2513bbc0bbf70800620b85a0620b841, 0x2513bbc0919146f04aefb6004aefb47, 0x2513bbc0972cecf04ed888b04ed8872, 0x23e80110b03089005badabb05badaa2, 0x2513bbc1445c85e0cfd69ad0cfd6994, 0x2513bbc155b8fc10de7fb090de7faf0, 0x2513bbc154f362d0deb2ab90deb2aa0, 0x2513bbc1432423b0cf52db70cf52d9e, 0x2513bbc25312525142dd685142dd66c, 0x2513bbc258f7c0d14e5851c14e58503, 0x2513bbc231df8d512f1a51a12f1a501, 0x2513bbc24bd593a1419ef0d1419eef4],
  #[0x2513bbc24e6d4d5143474a71434748e, 0x2513bbc24a6b1581411a88c1411a873, 0x2513bbc2665a5a41572dd361572dd1d, 0x2513bbc255fa683150bc2a4150bc28b, 0x2513bbc24d7a2341494956a14949551, 0x2513bbc267f725d15788f8b15788f72, 0x2513bbc269a80e21623b3b81623b39f, 0x2513bbc09a6041f238abb31238abb18, 0x2513bbc0a847380237f7753237f773a, 0x2513bbc07e17f83239dbf3d239dbf24, 0x2513bbc0914792c2391424f23914236, 0x2513bbc0b99e42f2370bdc22370bda9, 0x2513bbc07d1dfe3239e4cfe239e4ce5, 0x24cbb0a0b74197a23727e0223727de9, 0x2513bbc0578a17b23b14f8823b14f6f, 0x2513bbc0563223d23b1db3223b1db19],
  #[0x2513bbc09d7519c238885ed238885d4, 0x2513bbc0662393823aac7b623aac79d]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 50 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 2 = true := by decide +kernel
private theorem tested : checkRange 0 test 50 = true :=
  (checked_append 0 test 32 18 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 2 part32 part48))

theorem physical : PhysicalRow 50 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 50 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 50 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row50

namespace Row51

noncomputable def bounds : Array (Array Nat) := #[
  #[0x23e801103e4684001f97bba01f97ba1, 0x23e801104a12e410281d1eb0281d1d2, 0x23e801102a43cfd018a7409018a73f0, 0x23e801100ec7364008883b9008883a0, 0x23e8011049a211c02676ed702676ebe, 0x23e801103f011230214ab560214ab3d, 0x23e80110254cfb4012b1ff0012b1fd7, 0x239ff5f02edb2540199406c01994053, 0x23e80110256cd46012b68e8012b68cf, 0x23e8011019eb1160107342d01073414, 0x23e801102528b46012a8e1d012a8e04, 0x23e8011028f59340193cb640193cb4b, 0x239ff5f0101db9600b1832700b1830e, 0x23e801106dba9ff0379a8100379a7f7, 0x23e801109d9898f0506ceb20506ce99, 0x23e8011078dc45003da390603da38ed],
  #[0x23e80110783733703d30fdf03d30fc6, 0x23e80110a501d090558c92d0558c914, 0x23e80110bb24caf061ad9b8061ad99f, 0x239ff5f0b5897b905c90e7605c90e5d, 0x23e80110bd7c12706235f2106235f08, 0x23e80110924f96f04abb14404abb12b, 0x23e8011098fa39304f6f31404f6f2fb, 0x22bc4670b1c24e905c15aad05c15a94, 0x23e8011130ec5680cf4dc790cf4dc60, 0x23e801113feb7020dcf335e0dcf3345, 0x23e801113f47e160dcb73440dcb732b, 0x23e801112feb2780ce51d8f0ce51d76, 0x23e8011261da42014beb09014beb077, 0x23e8011269412eb156d58a4156d588b, 0x23e80112438d4b913860d9e13860d85, 0x23e801125d0486214afeaaf14afea96],
  #[0x23e801125e8b4df14d31dfc14d31de3, 0x23e8011259bbc13149b708d149b7074, 0x23e801127361eaf15fe187d15fe1864, 0x23e80112682eac515a4aaab15a4aa92, 0x23e801125f7766c152af3a7152af38e, 0x23e8011276334a2160f6bb4160f6b9b, 0x23e801127981b8b16b23d5216b23d39, 0x23e80110850670323996a03239969ea, 0x23e80110914792e2391425023914237, 0x23e801105b57c5523afaf7b23afaf62, 0x23e801107a8fb2b239fe6ad239fe694, 0x23e801108534074239962d5239962bc, 0x23e80110618086223acf58423acf56b, 0x239ff5f091631a323913d8f23913d76, 0x23e80110696f99223a926c423a926ab, 0x23e8011052215a123b37bbf23b37ba6],
  #[0x23e8011072dd18823a43fe423a43fcb, 0x23e801104abdbc223b6349d23b63484, 0x23e80110578a17c23b14f8823b14f6f]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 51 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 3 = true := by decide +kernel
private theorem tested : checkRange 0 test 51 = true :=
  (checked_append 0 test 32 19 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 3 part32 part48))

theorem physical : PhysicalRow 51 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 51 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 51 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row51

namespace Row52

noncomputable def bounds : Array (Array Nat) := #[
  #[0x196658001fd8f1d011a44fb011a44e2, 0x196658003225a4501ea40fe01ea40e5, 0x196658001ff598301673afa01673ae1, 0x196658001be075a0107342c01073413, 0x196658002dc9c8601a15de101a15dc8, 0x19665800266a93a017785e8017785cf, 0x196658000570222003cb93a003cb921, 0x191e4ce01978853011bbc55011bbc3c, 0x1966580008d49510063d9d50063d9bc, 0x196658001f9bac901477ac401477aab, 0x1966580008e7c770063d9d50063d9bc, 0x1966580023488b6018e55a3018e558a, 0x191e4ce023a1b7e01486cf201486cd9, 0x1966580090302dd049fd942049fd929, 0x19665800be136f6062985450629852c, 0x196658009dba1900511df410511df28],
  #[0x196658009b2d4fc050275a30502758a, 0x19665800c80a3810690d1250690d10c, 0x19665800dd87c40075123e4075123cb, 0x191e4ce0d2658c806df461006df45f7, 0x19665800dc3e0470742cd3d0742cd24, 0x19665800b29e6fd05c5e57f05c5e566, 0x19665800bd86b8b06326303063262ea, 0x183a9d60d46f65e06f3497206f34959, 0x196658013fd71aa0e03f6700e03f657, 0x196658014cc6c8c0ed612250ed6120c, 0x196658014c341ae0ecbc6b00ecbc697, 0x196658013efde8f0dedc4870dedc46e, 0x196658026837b141508631b15086302, 0x19665802721ad7915bfcfd415bfcfbb, 0x196658024aa931a13cea9d413cea9bb, 0x196658026672bb914fdab4914fdab30],
  #[0x1966580264acde315150a4b15150a32, 0x196658025e6d28a14e65dc914e65db0, 0x1966580276d5d12164590a216459089, 0x196658027412ebf15f4386d15f43854, 0x196658026891a21157589961575897d, 0x196658027d04ce51657fda31657fd8a, 0x1966580282e6d6b17048b9117048b78, 0x1966580072a811e23a4471023a446f7, 0x1966580064da1f523ab57a923ab5790, 0x19665800650273223ab52e023ab52c7, 0x19665800578a17b23b14f8823b14f6f, 0x19665800578a17b23b14f8823b14f6f, 0x19665800578a17b23b14f8823b14f6f, 0x191e4ce04abdbc223b6349d23b63484, 0x1966580091631a023913d8e23913d75, 0x19665800578a17c23b14f8823b14f6f],
  #[0x196658007a8fb2b239fe6ad239fe694, 0x19665800563223d23b1db3123b1db18, 0x196658008eb28bf2392ed552392ed3c, 0x183a9d60563223d23b1db3223b1db19]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 52 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 4 = true := by decide +kernel
private theorem tested : checkRange 0 test 52 = true :=
  (checked_append 0 test 32 20 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 4 part32 part48))

theorem physical : PhysicalRow 52 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 52 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 52 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row52

namespace Row53

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0eb688ea0a4890c90a4890b0, 0x2513bbc0fe88f780b25fd6e0b25fd55, 0x2513bbc0fbed4be0adb3f020adb3ee9, 0x2513bbc0e1b596b09c3754a09c37531, 0x2513bbc0fe9582f0b08a3510b08a338, 0x2513bbc0ebae7f00a5aceb00a5ace97, 0x2513bbc0fb9440a0a9fa8590a9fa840, 0x24cbb0a10ef2bef0b8949270b89490e, 0x2513bbc0ebae34a0a2446180a2445ff, 0x2513bbc0fc574da0aee939d0aee9384, 0x2513bbc0f3a86dd0a5aceb00a5ace97, 0x2513bbc0feced050b050c2c0b050c13, 0x24cbb0a10c83f4b0b3a67a70b3a678e, 0x2513bbc2684593d16f3709016f37077, 0x2513bbc2688962f168b90a2168b9089, 0x2513bbc275dac41175e791d175e7904],
  #[0x2513bbc271c098c16d2ab6216d2ab49, 0x2513bbc26df23be1636606e16366055, 0x2513bbc24f9631e151f43c8151f43af, 0x24cbb0a26182f0515ae72a915ae7290, 0x2513bbc24476e511521bdea1521bdd1, 0x2513bbc25d13a2116b4bbe616b4bbcd, 0x2513bbc253f030a15a2fc4515a2fc2c, 0x23e801125c95a88160c0ba4160c0b8b, 0x2513bbc07c439fd0a4f8fbf0a4f8fa6, 0x2513bbc090678a20a5398e10a5398c8, 0x2513bbc09ae953a0acddf5a0acddf41, 0x2513bbc07ffa4e40aa952a40aa9528b, 0x2513bbc0f02bb0108427ed208427eb9, 0x2513bbc0c820ba206c933a706c9338e, 0x2513bbc0fcdc53208b3f77f08b3f766, 0x2513bbc0e1e6a2007da52ce07da52b5],
  #[0x2513bbc0e567ef407c3e11207c3e0f9, 0x2513bbc0e2805810797dba60797db8d, 0x2513bbc0c423c49067b63f6067b63dd, 0x2513bbc0bb336c3068d7a3f068d7a26, 0x2513bbc0c1a026c0691a15e0691a145, 0x2513bbc0c97392506d748dd06d748c4, 0x2513bbc09e7a47f055d7b5c055d7b43, 0x2513bbc16bc586e0bf456bd0bf456a4, 0x2513bbc17c00f790c4967d20c4967b9, 0x2513bbc18ef6fdb0d06bd5e0d06bd45, 0x2513bbc18bb6dc40d097ca80d097c8f, 0x2513bbc16244ee50bf5097d0bf50964, 0x2513bbc17e41ea60c523b0f0c523af6, 0x24cbb0a16f788310bed87d50bed87bc, 0x2513bbc19ab2ec50d78450e0d7844f5, 0x2513bbc1b4c914c0e315abb0e315aa2],
  #[0x2513bbc181147550d1002a10d100288, 0x2513bbc18dcc24b0d1bc0600d1bc047, 0x2513bbc1c3b04660e9c14bb0e9c14a2, 0x23e80111a6c20040dd0a0fd0dd0a0e4, 0x196658018e500350d0fc22e0d0fc215]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 53 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 5 = true := by decide +kernel
private theorem tested : checkRange 0 test 53 = true :=
  (checked_append 0 test 32 21 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 5 part32 part48))

theorem physical : PhysicalRow 53 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 53 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 53 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row53

namespace Row54

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0f3a86de0a5aceb00a5ace97, 0x2513bbc105ece840b4197050b4196ec, 0x2513bbc1011428d0ad8e5450ad8e52c, 0x2513bbc0e9ea56009d7fa9e09d7fa85, 0x2513bbc106d0a2c0b25fd6e0b25fd55, 0x2513bbc0f3ce83c0a87a2fe0a87a2e5, 0x2513bbc1074c91b0abe86bd0abe86a4, 0x24cbb0a119c1d020baf59770baf595e, 0x2513bbc0f8514570a5e2cf50a5e2cdc, 0x2513bbc107ac3c60b2ec60b0b2ec5f2, 0x2513bbc0fff3a6f0a938b840a938b6b, 0x2513bbc106a32730b2b6e620b2b6e49, 0x24cbb0a1166e1af0b5862190b586200, 0x2513bbc2659364b167ed70a167ed6f1, 0x2513bbc263be1151604abaa1604ab91, 0x2513bbc2731c07516ef6a0a16ef69f1],
  #[0x2513bbc26dcf74716543fee16543fd5, 0x2513bbc2686d8bf15b5e27215b5e259, 0x2513bbc248f1021149783bc149783a3, 0x24cbb0a25aad11615191b6515191b4c, 0x2513bbc23e85d4c1493df141493defb, 0x2513bbc259e89c71637128116371268, 0x2513bbc24f5a824152c23ec152c23d3, 0x23e80112582be2b1594157915941560, 0x2513bbc0770f3700aa9db4a0aa9db31, 0x2513bbc08e857f60ac33ec10ac33ea8, 0x2513bbc09bac8610b3049870b30496e, 0x2513bbc07e845ca0af6bd0b0af6bcf2, 0x2513bbc0d2be33d073134e4073134cb, 0x2513bbc0a87e89505b7df4a05b7df31, 0x2513bbc0e1101a207ae041007ae03f7, 0x2513bbc0c559da306d91e2706d91e0e],
  #[0x2513bbc0c8893a606bff5cd06bff5b4, 0x2513bbc0c4127d2068346e3068346ca, 0x2513bbc0a3fae2b05611dcb05611db2, 0x2513bbc09e7106a059c2a11059c29f8, 0x2513bbc0a3cfff205952c9905952c80, 0x2513bbc0ab1a01705cc353805cc351f, 0x2513bbc07ef1b6b04586c5d04586c44, 0x2513bbc17ad82e00ca434cd0ca434b4, 0x2513bbc18b91d310cf909760cf9095d, 0x2513bbc19d6efd50db6d39d0db6d384, 0x2513bbc19928b7d0dac8add0dac8ac4, 0x2513bbc16fde7fe0c9e9e6e0c9e9e55, 0x2513bbc18f468db0d0d45be0d0d45a5, 0x24cbb0a17ff0c290ca20c350ca20c1c, 0x2513bbc1a905d390e28476f0e284756, 0x2513bbc1c2c77f00edad7140edad6fb],
  #[0x2513bbc18d3ff770db289b40db2899b, 0x2513bbc19c6798a0dcb7a630dcb7a4a, 0x2513bbc1d3190cd0f51ad530f51ad3a, 0x23e80111b5bcf0a0e86a0da0e86a0c1, 0x196658019d29f8a0dbf43b20dbf4399, 0x2513bbc0520882223b37e2223b37e09]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 54 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 6 = true := by decide +kernel
private theorem tested : checkRange 0 test 54 = true :=
  (checked_append 0 test 32 22 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 6 part32 part48))

theorem physical : PhysicalRow 54 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 54 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 54 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row54

namespace Row55

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0faa74180af6f99e0af6f985, 0x2513bbc10db17920bd007aa0bd00791, 0x2513bbc10d48c540b90a8c70b90a8ae, 0x2513bbc0f1101cf0a6405f60a6405dd, 0x2513bbc10d114a20bbe1e290bbe1e10, 0x2513bbc0fb5ff610b088d450b088d2c, 0x2513bbc10617a1c0b33b8080b33b7ef, 0x24cbb0a1194a6740c19e8570c19e83e, 0x2513bbc0f5ae57c0aa851ba0aa851a1, 0x2513bbc106909f20b6e70290b6e7010, 0x2513bbc0fe4407c0aeece8f0aeece76, 0x2513bbc10d7a42f0baab69a0baab681, 0x24cbb0a117d2b7c0bce5e3c0bce5e23, 0x2513bbc27534af317464aab17464a92, 0x2513bbc2758018c16d28dfb16d28de2, 0x2513bbc281c8f8b179fbef8179fbedf],
  #[0x2513bbc27c80a3b171ce9da171ce9c1, 0x2513bbc2795c33c1670f2e11670f2c8, 0x2513bbc25d70b41155d0ff7155d0fde, 0x24cbb0a26db980415fd055815fd053f, 0x2513bbc254299c7156d25f1156d25d8, 0x2513bbc26c429e61703bf381703bf1f, 0x2513bbc2620a1fb15e81eca15e81eb1, 0x23e801126b8ce89164a7650164a7637, 0x2513bbc07937a7d0a4948ab0a494892, 0x2513bbc08aec6c40a30977c0a309763, 0x2513bbc093f47710ab856c80ab856af, 0x2513bbc07a54ebe0ab06b110ab06af8, 0x2513bbc0fe92ae308a714f308a714da, 0x2513bbc0d94df9f073442740734425b, 0x2513bbc10863de60907e11f0907e106, 0x2513bbc0f17ef19083a9aa8083a9a8f],
  #[0x2513bbc0ee22be708005b2e08005b15, 0x2513bbc0f04640807feff1007fefef7, 0x2513bbc0d1ed90006e3d1f306e3d1da, 0x2513bbc0c820ba206c933a706c9338e, 0x2513bbc0cd9f39806d6ff4d06d6ff34, 0x2513bbc0d6c9d50072d5c45072d5c2c, 0x2513bbc0adcfe2405b4bf7a05b4bf61, 0x2513bbc17f5c3e60c4f8e940c4f8e7b, 0x2513bbc18f2dc660cacf6750cacf65c, 0x2513bbc1a2e74bf0d6a6b7a0d6a6b61, 0x2513bbc1a106da70d6d45b70d6d459e, 0x2513bbc17a647e60c4f24a30c4f248a, 0x2513bbc19069f510cb19e460cb19e2d, 0x24cbb0a1844dfd10c4dc48b0c4dc472, 0x2513bbc1abfb6630dd519480dd5192f, 0x2513bbc1c7b11fe0e9958750e99585c],
  #[0x2513bbc198ac3330d6ec0890d6ec070, 0x2513bbc1a21561b0d7a17a30d7a178a, 0x2513bbc1d3382010efd073a0efd0721, 0x23e80111bb1f1300e35e86f0e35e856, 0x19665801a4afa3f0d757c9a0d757c81, 0x2513bbc052215a123b37bbf23b37ba6, 0x2513bbc07d3e510239e4837239e481e]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 55 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 7 = true := by decide +kernel
private theorem tested : checkRange 0 test 55 = true :=
  (checked_append 0 test 32 23 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 7 part32 part48))

theorem physical : PhysicalRow 55 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 55 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 55 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row55

namespace Row56

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc0f1995f00a72c6d60a72c6bd, 0x2513bbc1038e2230b53169c0b531683, 0x2513bbc1033c0d00affbb850affbb6c, 0x2513bbc0e67d91509dca8cf09dca8b6, 0x2513bbc104c29a80b46ec1d0b46ec04, 0x2513bbc0f1047770a9ad56f0a9ad556, 0x2513bbc0fe3dec10ab08cc30ab08caa, 0x24cbb0a1107742a0b9ca1860b9ca16d, 0x2513bbc0eca69140a390aa40a390a8b, 0x2513bbc0fc1662b0b0533990b053380, 0x2513bbc0f5e86040a81823f0a818226, 0x2513bbc102f2e350b35186e0b351855, 0x24cbb0a10ea16840b4b33d30b4b33ba, 0x2513bbc264a2cf31659671f16596706, 0x2513bbc26317f1d15d286e015d286c7, 0x2513bbc2733add116b0c9f116b0c9d8],
  #[0x2513bbc26c1ce8b162588e1162588c8, 0x2513bbc26721eaa15719c4815719c2f, 0x2513bbc246b00eb145961881459616f, 0x24cbb0a2591468014f4d85414f4d83b, 0x2513bbc23cff869146bb4c9146bb4b0, 0x2513bbc25a03145160e7322160e7309, 0x2513bbc24d716eb14f4924914f49230, 0x23e8011258310171552ea9a1552ea81, 0x2513bbc0806c4460aaeec660aaeec4d, 0x2513bbc09cf4a4c0aba665e0aba6645, 0x2513bbc0ac380420b4740d70b4740be, 0x2513bbc08ac64580b1cb0670b1cb04e, 0x2513bbc0eba285f07f0899507f0897c, 0x2513bbc0c2fb7ae0674dda80674dd8f, 0x2513bbc0f90af6f0867932c08679313, 0x2513bbc0dfb824e07926b0a07926af1],
  #[0x2513bbc0dfcac270768791f07687906, 0x2513bbc0dc4a8b607450acc07450ab3, 0x2513bbc0bc54b58062130540621303b, 0x2513bbc0b6e56dc062f7c23062f7c0a, 0x2513bbc0bc76d3d063ae439063ae420, 0x2513bbc0c3cf9ad067c7741067c7728, 0x2513bbc097ecff204fd0c7104fd0c58, 0x2513bbc1901de9d0d04cbdc0d04cbc3, 0x2513bbc1a05a2950d61cd5b0d61cd42, 0x2513bbc1b23b1c40e136f610e136f48, 0x2513bbc1b01cd3b0e1d23a00e1d2387, 0x2513bbc189b81c70cfedf490cfedf30, 0x2513bbc1a2e74bf0d6a6b7a0d6a6b61, 0x24cbb0a19708f3e0d0cf2c90d0cf2b0, 0x2513bbc1bb67faf0e8471940e84717b, 0x2513bbc1d6ebf390f48ce300f48ce17],
  #[0x2513bbc1a5f284d0e11cc280e11cc0f, 0x2513bbc1b24585c0e2f4d560e2f4d3d, 0x2513bbc1e3b310f0fb180270fb1800e, 0x23e80111cb194860ee44e440ee44e2b, 0x19665801b52f4770e2a4ba60e2a4b8d, 0x2513bbc0696f99223a926c423a926ab, 0x2513bbc0616ba3123acf7e823acf7cf, 0x2513bbc0520882223b37e2223b37e09]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 56 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 8 = true := by decide +kernel
private theorem tested : checkRange 0 test 56 = true :=
  (checked_append 0 test 32 24 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 8 part32 part48))

theorem physical : PhysicalRow 56 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 56 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 56 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row56

namespace Row57

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc100fa9740b167f390b167f20, 0x2513bbc111aa04b0bf21c810bf21c68, 0x2513bbc10fa16480ba93d800ba93d67, 0x2513bbc0f73be7a0a97d4e30a97d4ca, 0x2513bbc113559390bea1fc20bea1fa9, 0x2513bbc0ffff8800b3ba2b20b3ba299, 0x2513bbc112840b40b7a186b0b7a1852, 0x24cbb0a123127460c5ffb0b0c5ffaf2, 0x2513bbc10187ef70afcb3400afcb327, 0x2513bbc10fa07de0bcdb4140bcdb3fb, 0x2513bbc10a63f8f0b4816840b48166b, 0x2513bbc1121c2c70bea1fc20bea1fa9, 0x24cbb0a121510ea0c1f56840c1f566b, 0x2513bbc26c5c00716ab68b616ab689d, 0x2513bbc26ab0d5c163d24e1163d24c8, 0x2513bbc279272451720f0b81720f09f],
  #[0x2513bbc272b76e91682f3951682f37c, 0x2513bbc26df3e9715efc4f715efc4de, 0x2513bbc24f92a2314cd394414cd392b, 0x24cbb0a2614b4931558bd861558bd6d, 0x2513bbc246d17bb14cc3b7a14cc3b61, 0x2513bbc2628caca166d58cc166d58b3, 0x2513bbc255e628a155b03ad155b0394, 0x23e80112605371115d0acaa15d0ac91, 0x2513bbc06fb64160aa8047b0aa80462, 0x2513bbc079aaa0e0a8f54930a8f547a, 0x2513bbc07ae802c0af04eb20af04e99, 0x2513bbc0671f0b20ae7b1e80ae7b1cf, 0x2513bbc0dd50d7f07825bd507825bbc, 0x2513bbc0b38489b0603b2e50603b2cc, 0x2513bbc0e87823407eb815e07eb8145, 0x2513bbc0cf4194b071e4204071e41eb],
  #[0x2513bbc0cef244606f9a80606f9a7ed, 0x2513bbc0ce45cde06d54cb906d54ca0, 0x2513bbc0af6975b05bc698905bc6970, 0x2513bbc0a4e13bd05c5275d05c52744, 0x2513bbc0aac785c05ca298905ca2970, 0x2513bbc0b4fa8530617ba940617ba7b, 0x2513bbc0886dbca0499c5530499c53a, 0x2513bbc178014c80c3d35680c3d354f, 0x2513bbc1871446b0c9a8dea0c9a8dd1, 0x2513bbc19b16d890d58e8ce0d58e8b5, 0x2513bbc197ad38c0d4f098e0d4f0975, 0x2513bbc16f894630c391bb00c391b97, 0x2513bbc18b401d80ca965230ca9650a, 0x24cbb0a17c777090c40131f0c401306, 0x2513bbc1a737d9a0dc5f9dd0dc5f9c4, 0x2513bbc1c0bec590e81f6fc0e81f6e3],
  #[0x2513bbc18e8822d0d50bf5e0d50bf45, 0x2513bbc19ba6f550d6813380d68131f, 0x2513bbc1d0b50bd0ef56da40ef56d8b, 0x23e80111b52f4770e2a4ba60e2a4b8d, 0x196658019bfbc870d6307b20d630799, 0x2513bbc0650273223ab52e023ab52c7, 0x2513bbc052215a123b37bbe23b37ba5, 0x2513bbc0662393823aac7b623aac79d, 0x2513bbc0563223d23b1db3223b1db19]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 57 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 9 = true := by decide +kernel
private theorem tested : checkRange 0 test 57 = true :=
  (checked_append 0 test 32 25 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 9 part32 part48))

theorem physical : PhysicalRow 57 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 57 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 57 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row57

namespace Row58

noncomputable def bounds : Array (Array Nat) := #[
  #[0x24cbb0a0dd676e209bfa6b309bfa69a, 0x24cbb0a0f22a10c0a99b5b20a99b599, 0x24cbb0a0f04243a0a513acd0a513ab4, 0x24cbb0a0d331c86092a1a17092a19fe, 0x24cbb0a0f11a46b0a8b96bc0a8b96a3, 0x24cbb0a0dec589409da626209da6249, 0x24cbb0a0e9aa2ff09fb05c609fb05ad, 0x2483a580ff2f4630ae3f2110ae3f1f8, 0x24cbb0a0d9fb0a1097a078b097a0772, 0x24cbb0a0ecdc2820a461a470a461a2e, 0x24cbb0a0e22c0ac09c0d1fc09c0d1e3, 0x24cbb0a0f1fcd3c0a78578f0a785776, 0x2483a580fc9eb8e0a9503730a95035a, 0x24cbb0a2691ce261749e0cf1749e0b6, 0x24cbb0a269c046b16cb39b316cb399a, 0x24cbb0a2778ad8917a0a84b17a0a832],
  #[0x24cbb0a273ee57917208ece17208eb5, 0x24cbb0a271553551670e8181670e7ff, 0x24cbb0a252a6c26155d8c4d155d8c34, 0x2483a582640d84915f7b8eb15f7b8d2, 0x24cbb0a246273d4156a37f3156a37da, 0x24cbb0a25d1986c16fc922516fc920c, 0x24cbb0a2571028f15f05ac315f05aaa, 0x239ff5f25efe36316477f7a16477f61, 0x24cbb0a08f218350a32d23d0a32d224, 0x24cbb0a0a9e92730a4975ab0a497592, 0x24cbb0a0ba8252d0ae227830ae2276a, 0x24cbb0a09b41fc90aaca4e40aaca4cb, 0x24cbb0a1035536508f7583a08f75821, 0x24cbb0a0ddca4680785845207858439, 0x24cbb0a111714010973dc640973dc4b, 0x24cbb0a0f73f5ca0898fb7f0898fb66],
  #[0x24cbb0a0fa97dd80879500d08794ff4, 0x24cbb0a0f75bf6a0856ec440856ec2b, 0x24cbb0a0d91d94a073442740734425b, 0x24cbb0a0d1bbf370741056f07410556, 0x24cbb0a0d91938c075059dd075059c4, 0x24cbb0a0de496640789cbcd0789cbb4, 0x24cbb0a0b530edd0613c4950613c47c, 0x24cbb0a16a2b82e0bf4bd710bf4bd58, 0x24cbb0a17b09afe0c469b3c0c469b23, 0x24cbb0a18cc1e1a0cfe7d820cfe7d69, 0x24cbb0a18a732890d0b86e20d0b86c9, 0x24cbb0a162eec7a0bf6de960bf6de7d, 0x24cbb0a17cb0d420c4f90590c4f9040, 0x2483a58170566f50bf1c84b0bf1c832, 0x24cbb0a196442cd0d72cdd30d72cdba, 0x24cbb0a1b24585c0e2f4d560e2f4d3d],
  #[0x24cbb0a17fb71ba0d0f09680d0f094f, 0x24cbb0a18bf39e90d1ed6030d1ed5ea, 0x24cbb0a1bf28a100e94c53a0e94c521, 0x239ff5f1a4eec7f0dcd44060dcd43ed, 0x191e4ce18ea9f2b0d12ead50d12eabc, 0x24cbb0a052215a123b37bbe23b37ba5, 0x24cbb0a0696f99223a926c423a926ab, 0x24cbb0a0563223d23b1db3223b1db19, 0x24cbb0a0520882223b37e2223b37e09, 0x24cbb0a07a7f39e239fe90e239fe8f5]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 58 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 10 = true := by decide +kernel
private theorem tested : checkRange 0 test 58 = true :=
  (checked_append 0 test 32 26 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 10 part32 part48))

theorem physical : PhysicalRow 58 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 58 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 58 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row58

theorem rows42To59 : RowRange 42 17 :=
  (join_rows 42 16 1 (join_rows 42 8 8 (join_rows 42 4 4 (join_rows 42 2 2 (join_rows 42 1 1 (singleton_row 42 Row42.physical) (singleton_row 43 Row43.physical)) (join_rows 44 1 1 (singleton_row 44 Row44.physical) (singleton_row 45 Row45.physical))) (join_rows 46 2 2 (join_rows 46 1 1 (singleton_row 46 Row46.physical) (singleton_row 47 Row47.physical)) (join_rows 48 1 1 (singleton_row 48 Row48.physical) (singleton_row 49 Row49.physical)))) (join_rows 50 4 4 (join_rows 50 2 2 (join_rows 50 1 1 (singleton_row 50 Row50.physical) (singleton_row 51 Row51.physical)) (join_rows 52 1 1 (singleton_row 52 Row52.physical) (singleton_row 53 Row53.physical))) (join_rows 54 2 2 (join_rows 54 1 1 (singleton_row 54 Row54.physical) (singleton_row 55 Row55.physical)) (join_rows 56 1 1 (singleton_row 56 Row56.physical) (singleton_row 57 Row57.physical))))) (singleton_row 58 Row58.physical))

#print axioms rows42To59
run_cmd do
  for n in #[``Row42.physical, ``Row43.physical, ``Row44.physical, ``Row45.physical, ``Row46.physical, ``Row47.physical, ``Row48.physical, ``Row49.physical, ``Row50.physical, ``Row51.physical, ``Row52.physical, ``Row53.physical, ``Row54.physical, ``Row55.physical, ``Row56.physical, ``Row57.physical, ``Row58.physical] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
