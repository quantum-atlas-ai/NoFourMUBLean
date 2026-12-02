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

namespace Row72

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc2946759c1ab945ad1ab94594, 0x2513bbc29890ab71a6d68cd1a6d68b4, 0x2513bbc2907ceea1955847919558460, 0x2513bbc292bf9741a00d8041a00d7eb, 0x2513bbc296391b61a3a4f021a3a4ee9, 0x2513bbc2975428b1ae0032e1ae00315, 0x2513bbc293addd419c72fc119c72fa8, 0x24cbb0a297fb902197c7cc5197c7cac, 0x2513bbc2988bfe81ac908441ac9082b, 0x2513bbc29aa48c019de430919de42f0, 0x2513bbc296e07a01a47104d1a471034, 0x2513bbc2967d1791990974e19909735, 0x24cbb0a28dede3e187b8689187b8670, 0x2513bbc1105b35a0a2907e70a2907ce, 0x2513bbc0feaf22d09ae544609ae542d, 0x2513bbc0f5edeb0099268bc099268a3],
  #[0x2513bbc1136b2470a93976b0a939752, 0x2513bbc0f752e3a09d18f1a09d18f01, 0x2513bbc0f4157be096ae29a096ae281, 0x24cbb0a1122be720a70ebc50a70ebac, 0x2513bbc0fb5e6cb094d1b05094d1aec, 0x2513bbc0f8f6e6909352ce809352ccf, 0x2513bbc0fce8f8a099da5b0099da597, 0x23e80110e2eb0bd08b8cbf808b8cbdf, 0x2513bbc0b7e88e406111dec06111dd3, 0x2513bbc0cd8fdc006d6b29506d6b27c, 0x2513bbc0aa2191b059b88ed059b88d4, 0x2513bbc093dff3404daac0e04daabf5, 0x2513bbc08e3a2fe0a62ac470a62ac2e, 0x2513bbc0a136d800afc62a00afc6287, 0x2513bbc0957ab6b0aa99ea80aa99e8f, 0x2513bbc0a20bbb90a8422280a84220f],
  #[0x2513bbc07d637210aa40cba0aa40ca1, 0x2513bbc083e6d8b0aeb3adf0aeb3ac6, 0x2513bbc0700ea1e0ae7baea0ae7bad1, 0x2513bbc0a13f3870ac3f09c0ac3f083, 0x2513bbc08e298700b0b60830b0b606a, 0x2513bbc081a5e630a7c12180a7c11ff, 0x2513bbc09213fbe0aeff9560aeff93d, 0x2513bbc0e95d14d0aceec210aceec08, 0x2513bbc0e26086d0a48afbe0a48afa5, 0x2513bbc0fecd46b0b760d140b760cfb, 0x2513bbc0e35abcb0ab602940ab6027b, 0x2513bbc0ecdb1fc0aacf6f10aacf6d8, 0x2513bbc0f19491a0b16251e0b162505, 0x24cbb0a0d8398860a00d38d0a00d374, 0x2513bbc0f931a5d0bf28e4f0bf28e36, 0x2513bbc0ed4572a0b4c9aae0b4c9a95],
  #[0x2513bbc0fe79c310bb4733d0bb47324, 0x2513bbc0ee654c90b71e1da0b71e1c1, 0x2513bbc0fa29e630c2baa060c2ba9ed, 0x23e8011102745d60bfbcd0e0bfbccf5, 0x19665800ea839c50ad0f1590ad0f140, 0x2513bbc03fab1e9020356650203564c, 0x2513bbc01b8c39c00e4a7a700e4a78e, 0x2513bbc051481f302b3fd9502b3fd7c, 0x2513bbc0388755f01d802d101d802b8, 0x2513bbc025eb701013c1216013c11fd, 0x24cbb0a05c8739e02eb040a02eb03f1, 0x2513bbc018d96f500ca222d00ca2214, 0x2513bbc018ca82800c7983e00c79825, 0x2513bbc019ce6cf0111cd380111cd1f, 0x2513bbc00fde2a3009c1252009c1239, 0x23e801100d369640072212b00722112],
  #[0x210b5bb00c73af00064b3970064b37e, 0x24cbb0a0282b43e018cfc87018cfc6e, 0x2513bbc18dc38b511d54a8311d54a6a, 0x2513bbc1aa368371208d1541208d13b, 0x2513bbc19a1d15612599ba212599b89, 0x2513bbc19c5739312e78fb612e78f9d, 0x2513bbc1bb7d76a131bce81131bce68, 0x2513bbc052215a123b37bbf23b37ba6]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 72 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 8 = true := by decide +kernel
private theorem tested : checkRange 0 test 72 = true :=
  (checked_append 0 test 32 40 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 24 part32 (checked_append 48 test 16 8 part48 part64)))

theorem physical : PhysicalRow 72 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 72 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 72 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row72

namespace Row73

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc2957b1181a3c012f1a3c0116, 0x2513bbc29558e5219e3eca919e3ec90, 0x2513bbc28d4eb3918cd30d418cd30bb, 0x2513bbc2934409f1982347f19823466, 0x2513bbc2944a76419b66d0519b66cec, 0x2513bbc2974757f1a51b7b41a51b79b, 0x2513bbc2922626019607bc019607ba7, 0x24cbb0a29250ab51909f1a41909f18b, 0x2513bbc298a95b21a5775431a57752a, 0x2513bbc295f1c9919602107196020ee, 0x2513bbc2960079f19d5d4c019d5d4a7, 0x2513bbc291b97541905f2761905f25d, 0x24cbb0a287cd2cd1808da891808da70, 0x2513bbc103f72b90a0c40ff0a0c40e6, 0x2513bbc0eec0f97096ee42c096ee413, 0x2513bbc0e97f2d109741f4009741f27],
  #[0x2513bbc104284580a622c350a622c1c, 0x2513bbc0e5a7fbf09867ec509867eac, 0x2513bbc0e5f30a8092c0496092c047d, 0x24cbb0a0fecf69b0a0ae6ea0a0ae6d1, 0x2513bbc0ed0e2e709085af109085ad8, 0x2513bbc0ec587fb090c3ed7090c3ebe, 0x2513bbc0f235d01097c760b097c75f2, 0x23e80110d55481a088062db088062c2, 0x2513bbc0c883cea069f2fd3069f2fba, 0x2513bbc0db43f71075b508f075b5076, 0x2513bbc0b79726a061cda54061cda3b, 0x2513bbc0a372fec055d5272055d5259, 0x2513bbc08577cad0ab7297f0ab72966, 0x2513bbc094693330b5157130b5156fa, 0x2513bbc08f67fd70ae658380ae6581f, 0x2513bbc098ed3ab0adb31620adb3149],
  #[0x2513bbc07796de70aff2b090aff2af0, 0x2513bbc07b24e490b1f19610b1f1948, 0x2513bbc064491620b313ed10b313eb8, 0x2513bbc095aef1e0b37557b0b375562, 0x2513bbc083a62390b5e89690b5e8950, 0x2513bbc076555310ae7a6130ae7a5fa, 0x2513bbc0827176c0b5bb12c0b5bb113, 0x2513bbc10309d060b69c2640b69c24b, 0x2513bbc0fa83a120add0a370add0a1e, 0x2513bbc119b98b10c0b732f0c0b7316, 0x2513bbc0fa2a2940b2d04d60b2d04bd, 0x2513bbc101170980b1f42bd0b1f42a4, 0x2513bbc10c9f9be0bb86d5d0bb86d44, 0x24cbb0a0eeb6fcb0a84d7210a84d708, 0x2513bbc1176ea460c98cf660c98cf4d, 0x2513bbc10856f750bcf15600bcf1547],
  #[0x2513bbc115b79c50c2a14130c2a13fa, 0x2513bbc109553eb0bfc2f680bfc2f4f, 0x2513bbc119bd89a0ccc01cb0ccc01b2, 0x23e801111ef5ebc0c861fc50c861fac, 0x19665801018ab920b42cce80b42cccf, 0x2513bbc035fff6b01c3eb2d01c3eb14, 0x2513bbc0162115800dc3c8300dc3c6a, 0x2513bbc0485f369027fdbca027fdbb1, 0x2513bbc0302f54701a706b601a7069d, 0x2513bbc01c356dc0102f1350102f11c, 0x24cbb0a053abac702afaa1402afa9fb, 0x2513bbc026bf42a013dae11013dadf8, 0x2513bbc00f73c68008d35df008d35c6, 0x2513bbc01af8d0f0131a7c80131a7af, 0x2513bbc01d38e560110e1fb0110e1e2, 0x23e8011008de3370063d9d50063d9bc],
  #[0x210b5bb008de3370063d9d50063d9bc, 0x24cbb0a025302bb01977a3601977a1d, 0x2513bbc179da5ca11f6440e11f643f5, 0x2513bbc18bd465911f3e98411f3e96b, 0x2513bbc17da0ca912651c0612651bed, 0x2513bbc17d493f212e2273912e22720, 0x2513bbc1953cbd912e71df012e71dd7, 0x2513bbc0578a17c23b14f8823b14f6f, 0x2513bbc071b431a23a4d08723a4d06e]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 73 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 9 = true := by decide +kernel
private theorem tested : checkRange 0 test 73 = true :=
  (checked_append 0 test 32 41 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 25 part32 (checked_append 48 test 16 9 part48 part64)))

theorem physical : PhysicalRow 73 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 73 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 73 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row73

namespace Row74

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc291ca30419af13ee19af13d5, 0x2513bbc290828ba19547b3f19547b26, 0x2513bbc284c507f1837ee871837ee6e, 0x2513bbc28d3af961903b93e1903b925, 0x2513bbc28f229aa191fbd3c191fbd23, 0x2513bbc2942f7bd19cb140319cb13ea, 0x2513bbc28b9cce318db49b418db499b, 0x24cbb0a28ac384f1881e0271881e00e, 0x2513bbc29558e5219e3eca919e3ec90, 0x2513bbc28ff36cb18ec2d5e18ec2d45, 0x2513bbc2915b6a41958b8be1958b8a5, 0x2513bbc28a6ef74187d415e187d4145, 0x24cbb0a27d4deff178205b017820597, 0x2513bbc0fb99d160a3616770a36165e, 0x2513bbc0e5e84890994a09c0994a083, 0x2513bbc0e184097099eebd4099eebbb],
  #[0x2513bbc0f95d1780a80b58e0a80b575, 0x2513bbc0dc0bb2609ad0fac09ad0f93, 0x2513bbc0dffb6060964275c09642743, 0x24cbb0a0f4196800a23b80e0a23b7f5, 0x2513bbc0e79d2d0093c8f69093c8f50, 0x2513bbc0e5e0c08093d5060093d5047, 0x2513bbc0ecfa8b409ba036009ba0347, 0x23e80110d03b92b08ba9ce808ba9ccf, 0x2513bbc0dd29e1d074dbf5a074dbf41, 0x2513bbc0efdf490080982f1080982d8, 0x2513bbc0cfcccc006dc38ad06dc3894, 0x2513bbc0bb59399061e1b8b061e1b72, 0x2513bbc08eebfdb0aaa52a70aaa528e, 0x2513bbc0a1bfef30b5e03ff0b5e03e6, 0x2513bbc0988a2cd0ac015d90ac015c0, 0x2513bbc0a37f2580adb31620adb3149],
  #[0x2513bbc078a16f00ad812df0ad812c6, 0x2513bbc086f4ef30b058ac80b058aaf, 0x2513bbc06c2b50a0b2441740b24415b, 0x2513bbc09e3197e0b4440a80b44408f, 0x2513bbc08bd26110b5199bd0b5199a4, 0x2513bbc07b98cf80ae7a6130ae7a5fa, 0x2513bbc08c4021d0b7589670b75894e, 0x2513bbc108689110bbf12e20bbf12c9, 0x2513bbc100b983d0b41cbb50b41cb9c, 0x2513bbc11bb8b810c4f7b720c4f7b59, 0x2513bbc0fdc67c50b6d96eb0b6d96d2, 0x2513bbc10084ba30b495d1f0b495d06, 0x2513bbc112c96ce0c1f5ed20c1f5eb9, 0x24cbb0a0f57be220ae9966d0ae99654, 0x2513bbc11d5662a0cedf4290cedf410, 0x2513bbc10def2810c1ee0cb0c1ee0b2],
  #[0x2513bbc1143814f0c41f2350c41f21c, 0x2513bbc10de9bc60c43b4b30c43b49a, 0x2513bbc121f2ac00d341ffb0d341fe2, 0x23e8011121207720cc5d1920cc5d179, 0x1966580103f8e4d0b82ea1a0b82ea01, 0x2513bbc018ec34100c7983e00c79825, 0x2513bbc00c51c6f0063d9d50063d9bc, 0x2513bbc02ac8bb7016cfe6d016cfe54, 0x2513bbc00fcfd4e0085a95e0085a945, 0x2513bbc001bf9e400139308001392ef, 0x24cbb0a034b2cb901a612f601a612dd, 0x2513bbc03f0a7cc01fdd5a701fdd58e, 0x2513bbc00fc6960008d35de008d35c5, 0x2513bbc01a78e5800df45ef00df45d6, 0x2513bbc031a1fc4018e55a3018e558a, 0x23e801101aa03a700e2149a00e21481],
  #[0x210b5bb0197161500d63ef500d63edc, 0x24cbb0a0143545d00d63ef600d63edd, 0x2513bbc175876eb11f6440e11f643f5, 0x2513bbc17f0199311da56bc11da56a3, 0x2513bbc17370cef125835341258351b, 0x2513bbc172ef0de12c8493d12c84924, 0x2513bbc183416c112c16d1012c16cf7, 0x2513bbc0a0d0b052385d7502385d737, 0x2513bbc0aa70200237dcd31237dcd18, 0x2513bbc0563df1723b1da0123b1d9e8]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 74 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 10 = true := by decide +kernel
private theorem tested : checkRange 0 test 74 = true :=
  (checked_append 0 test 32 42 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 26 part32 (checked_append 48 test 16 10 part48 part64)))

theorem physical : PhysicalRow 74 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 74 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 74 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row74

namespace Row75

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc291eac991a9d20831a9d206a, 0x2513bbc295f56641a4f3cfa1a4f3ce1, 0x2513bbc28c774ce19343c6619343c4d, 0x2513bbc28f656c819f137d119f137b8, 0x2513bbc2935f1a71a138c1e1a138c05, 0x2513bbc2956a86d1ac103021ac102e9, 0x2513bbc28f8fb3319bb065519bb063c, 0x24cbb0a293e74b5196e0919196e0900, 0x2513bbc295b7fba1ac558fa1ac558e1, 0x2513bbc297512c919d99c1319d99bfa, 0x2513bbc293860741a3975e71a3975ce, 0x2513bbc292e3f421975f78b1975f772, 0x24cbb0a288c8451186db34a186db331, 0x2513bbc0fdfe40909de094309de092a, 0x2513bbc0ec8a15a09599c2d09599c14, 0x2513bbc0e3e824a09447f8c09447f73],
  #[0x2513bbc10035cbf0a3e59a80a3e598f, 0x2513bbc0e4e2b7e097908380979081f, 0x2513bbc0e4a74920925d0930925d07a, 0x24cbb0a0ffdb92c0a0deb000a0deae7, 0x2513bbc0ec0275a0903233d09032324, 0x2513bbc0e7c3a2008eb81aa08eb8191, 0x2513bbc0eda774909606f7009606f57, 0x23e80110d2d18f9086d2672086d2659, 0x2513bbc0d8795b70733f7b30733f79a, 0x2513bbc0ed0a00607f704de07f704c5, 0x2513bbc0cc8a51906c7b1bc06c7b1a3, 0x2513bbc0b6b80ac0606f6cc0606f6b3, 0x2513bbc0944a6d30a4f16fb0a4f16e2, 0x2513bbc0a8198ce0b0264860b02646d, 0x2513bbc09c34cda0a7c45be0a7c45a5, 0x2513bbc0a8490590a76e1cf0a76e1b6],
  #[0x2513bbc0800f7820a83b6ca0a83b6b1, 0x2513bbc08c13c8a0acabb6f0acabb56, 0x2513bbc07577b0c0adacbe40adacbcb, 0x2513bbc0a5adb9d0ad0d0520ad0d039, 0x2513bbc09355a410afe596e0afe5955, 0x2513bbc0850f8000a7c28780a7c285f, 0x2513bbc0966b65f0b09d6d50b09d6bc, 0x2513bbc0f3379820b2023070b2022ee, 0x2513bbc0ecb49b40aabe9640aabe94b, 0x2513bbc107712110bc4f8e60bc4f8cd, 0x2513bbc0e976ef10af1a25a0af1a241, 0x2513bbc0ef04b2a0ace246e0ace2455, 0x2513bbc0fdcb66c0b7a8e780b7a8e5f, 0x24cbb0a0e185e680a536a420a536a29, 0x2513bbc105edb4c0c4f9d7f0c4f9d66, 0x2513bbc0f799c2f0b9f6bb00b9f6b97],
  #[0x2513bbc10138d830bd073310bd07318, 0x2513bbc0f7bd43f0bb3eae20bb3eac9, 0x2513bbc109b73300c9ad3850c9ad36c, 0x23e801110bac0c80c402c1a0c402c01, 0x19665800f0850420b081b110b081af8, 0x2513bbc018f309700c7983e00c79825, 0x2513bbc00c9581a0064b3960064b37d, 0x2513bbc02b2ce5d0173937c01739363, 0x2513bbc0105fe78008d35df008d35c6, 0x2513bbc001bf9e400139308001392ef, 0x24cbb0a034a0b8101a40b7701a40b5e, 0x2513bbc03ea03d401fa6f8801fa6f6f, 0x2513bbc00fc6960008d35de008d35c5, 0x2513bbc01b2a5c500eb609000eb6077, 0x2513bbc031a1fc4018e55a3018e558a, 0x23e8011019b738000d63ef500d63edc],
  #[0x210b5bb019e06cc00dc3c8300dc3c6a, 0x24cbb0a0153770f00e2149a00e21481, 0x2513bbc17dd0fee116b6d44116b6d2b, 0x2513bbc19244ea9117cf1fa117cf1e1, 0x2513bbc1847315911e145c211e145a9, 0x2513bbc18720de1126662e8126662cf, 0x2513bbc1a0042911284bc821284bc69, 0x2513bbc07a7f39e239fe90e239fe8f5, 0x2513bbc0563223d23b1db3223b1db19, 0x2513bbc0563df1723b1da0123b1d9e8, 0x2513bbc06952bab23a92a5923a92a40]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 75 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 11 = true := by decide +kernel
private theorem tested : checkRange 0 test 75 = true :=
  (checked_append 0 test 32 43 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 27 part32 (checked_append 48 test 16 11 part48 part64)))

theorem physical : PhysicalRow 75 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 75 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 75 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row75

namespace Row76

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc2955e05b1ae29f071ae29eee, 0x2513bbc294aec4d1a87d3551a87d33c, 0x2513bbc291f22011979696919796950, 0x2513bbc2957b1181a3c012f1a3c0116, 0x2513bbc295cc6f51a5655b41a56559b, 0x2513bbc2957a2571afb808a1afb8071, 0x2513bbc295717e71a0d8d611a0d8d48, 0x24cbb0a294f68b419b4d96019b4d947, 0x2513bbc296d5f8d1b0bf9a41b0bf98b, 0x2513bbc296543c11a1999191a199900, 0x2513bbc297044e11a8658991a865880, 0x2513bbc2944a76419b66d0519b66cec, 0x24cbb0a28eae79d18bd203118bd2018, 0x2513bbc1129d0bd0abd6f6a0abd6f51, 0x2513bbc0fdc5b050a1219930a12197a, 0x2513bbc0f7622350a15bb0d0a15baf4],
  #[0x2513bbc11286b4b0b0709760b07095d, 0x2513bbc0f3bffbe0a1fc9d70a1fc9be, 0x2513bbc0f761bf309ded4d809ded4bf, 0x24cbb0a10e9848f0aa9485c0aa94843, 0x2513bbc0ff9a7c809c16a0609c169ed, 0x2513bbc0fc20b3209bea4ed09bea4d4, 0x2513bbc103429170a38e22f0a38e216, 0x23e80110e557535092a9216092a91fd, 0x2513bbc0e40c691077dd2f0077dd2d7, 0x2513bbc0f726b6b084089db084089c2, 0x2513bbc0d2a505306fc712206fc7109, 0x2513bbc0bddaea306363a08063639ef, 0x2513bbc0ad845e50ad9e0330ad9e01a, 0x2513bbc0c644b6e0ba208c70ba208ae, 0x2513bbc0b7cac1b0b0afb700b0afb57, 0x2513bbc0c4cf1470b1cab640b1cab4b],
  #[0x2513bbc093b3bd00afcd0410afcd028, 0x2513bbc0a7419a10b42cab10b42ca98, 0x2513bbc08ac39720b41a1a90b41a190, 0x2513bbc0c24f5350b8258f10b8258d8, 0x2513bbc0af9df040b934f820b934f69, 0x2513bbc09add2a80b0226a00b022687, 0x2513bbc0b29c96b0ba60b730ba60b5a, 0x2513bbc0f1fe2d10aaeb5bd0aaeb5a4, 0x2513bbc0e826e590a30682c0a306813, 0x2513bbc106d21f40b4ca6a90b4ca690, 0x2513bbc0e8f43780a712b340a712b1b, 0x2513bbc0ec5594c0a4b72f00a4b72d7, 0x2513bbc0fba88d80b0a597d0b0a5964, 0x24cbb0a0dca000d09d6ee9409d6ee7b, 0x2513bbc109babe50be9ef130be9eefa, 0x2513bbc0f9115ab0b2415290b241510],
  #[0x2513bbc10341ab30b562bb90b562ba0, 0x2513bbc0f9ffc9d0b430b590b430b40, 0x2513bbc10de253b0c324b470c324b2e, 0x23e801110de36320bcbc2a20bcbc289, 0x19665800eeb6fcb0a84d7210a84d708, 0x2513bbc022889db012c205b012c2042, 0x2513bbc01202c9b00c9e24700c9e22e, 0x2513bbc0393aa8e02090f6902090f50, 0x2513bbc020358e70136295101362938, 0x2513bbc00f8571300ad8d0100ad8ce8, 0x24cbb0a041631880217b0cd0217b0b4, 0x2513bbc03d59b9d01f4d00d01f4cff4, 0x2513bbc00d7520f0083ac290083ac10, 0x2513bbc0224396d016220cc016220b3, 0x2513bbc0302d18001a2f7ab01a2f792, 0x23e80110193ef0400d8f94400d8f92b],
  #[0x210b5bb019e06cc00dc3c8300dc3c6a, 0x24cbb0a02247bf9018a90f8018a90df, 0x2513bbc17da3c0b1148cccd1148ccb4, 0x2513bbc18db5791114363a111436388, 0x2513bbc182a043e11c9001c11c90003, 0x2513bbc183a9e9b123a2d13123a2cfa, 0x2513bbc19950757124159b31241599a, 0x2513bbc0923a6e32390af982390af7f, 0x2513bbc087bf7792397c1152397c0fc, 0x2513bbc04abdbc223b6349d23b63484, 0x2513bbc0563223d23b1db3223b1db19, 0x2513bbc0563223d23b1db3223b1db19]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 76 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 12 = true := by decide +kernel
private theorem tested : checkRange 0 test 76 = true :=
  (checked_append 0 test 32 44 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 28 part32 (checked_append 48 test 16 12 part48 part64)))

theorem physical : PhysicalRow 76 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 76 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 76 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row76

namespace Row77

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc2929093c1abfecab1abfec92, 0x2513bbc295184fc1a6d64711a6d6458, 0x2513bbc28dd8408195594c0195594a7, 0x2513bbc29089dfa1a2345e01a2345c7, 0x2513bbc2941c55e1a2b918e1a2b9175, 0x2513bbc29537cce1add92281add920f, 0x2513bbc290627a819f09d0519f09cec, 0x24cbb0a2934bfaf199f4bb8199f4b9f, 0x2513bbc294a91701afe74ce1afe74b5, 0x2513bbc295ebac91a11e6ce1a11e6b5, 0x2513bbc293bd4df1a6ae6a71a6ae68e, 0x2513bbc292e7b46199ac805199ac7ec, 0x24cbb0a289deacf18a3648018a36467, 0x2513bbc0f9a66540a0619e10a0619c8, 0x2513bbc0e64972209692def09692dd6, 0x2513bbc0dff33c10963249e09632485],
  #[0x2513bbc0fa43de00a52a4220a52a409, 0x2513bbc0de0fdff097d5720097d5707, 0x2513bbc0e2372930948a5f60948a5dd, 0x24cbb0a0f79642d0a032bd90a032bc0, 0x2513bbc0e916aac0923fbf70923fbde, 0x2513bbc0e3bee5909122ee309122eca, 0x2513bbc0ed1b11d09962115099620fc, 0x23e80110cfaa184088a4357088a433e, 0x2513bbc0f91b169085f9309085f92f0, 0x2513bbc10bc6c300920f34c0920f333, 0x2513bbc0ec89f3407f315ab07f31592, 0x2513bbc0d7f1cf507302cf207302cd9, 0x2513bbc0a970c730a4a27dd0a4a27c4, 0x2513bbc0c12b8100b2138be0b2138a5, 0x2513bbc0b268a0d0a663ae50a663acc, 0x2513bbc0bed66290a83f7c30a83f7aa],
  #[0x2513bbc090d6bad0a6a348e0a6a3475, 0x2513bbc0a4697b10ab7736e0ab77355, 0x2513bbc08aa7e190acdc4700acdc457, 0x2513bbc0bc2396a0af9abbe0af9aba5, 0x2513bbc0aacb45a0b06be480b06be2f, 0x2513bbc097fdab40a83abd50a83abbc, 0x2513bbc0adc46420b36251b0b362502, 0x2513bbc0fcaf6850b3ef5190b3ef500, 0x2513bbc0f4d49290ad8ccf30ad8ccda, 0x2513bbc10ee97340bdeb47e0bdeb465, 0x2513bbc0f2199a00b02a77c0b02a763, 0x2513bbc0f34a3980ac4bf110ac4bef8, 0x2513bbc1073d1440ba4767b0ba47662, 0x24cbb0a0e9be68f0a732af50a732adc, 0x2513bbc112acd130c7a1fc90c7a1fb0, 0x2513bbc102bd0540bc2092e0bc20915],
  #[0x2513bbc107712110bc4f8e60bc4f8cd, 0x2513bbc102b1b010bc7dd9a0bc7dd81, 0x2513bbc1181dbde0cd31a1d0cd31a04, 0x23e8011114df92c0c51c2d20c51c2b9, 0x19665800f78bbf20b10895d0b108944, 0x2513bbc00c87e0b0063d9d50063d9bc, 0x2513bbc031a9442018d88d1018d88b8, 0x2513bbc010b938700ba99d400ba99bb, 0x2513bbc016c30aa00bf7f8a00bf7f71, 0x2513bbc025370cd012c4223012c420a, 0x24cbb0a010cc994008a8dfd008a8de4, 0x2513bbc06460b620328eeb80328ee9f, 0x2513bbc0347cf5601a4e01101a4dff8, 0x2513bbc03dcca0f01f8310f01f830f6, 0x2513bbc0569b73202b806b002b80697, 0x23e801103f6f74f020168c7020168ae],
  #[0x210b5bb03eff6c701fe9b3a01fe9b21, 0x24cbb0a030fa39701a59ba601a59b8d, 0x2513bbc178f6ae710e5cdb310e5cd9a, 0x2513bbc183e43a110d2fa8310d2fa6a, 0x2513bbc17a6be8f1156007e11560065, 0x2513bbc17d97b0511cd579d11cd5784, 0x2513bbc18e602c611d0edad11d0ed94, 0x2513bbc0c0a3e93236a3b60236a3b47, 0x2513bbc0a8b26e3237f61c3237f61aa, 0x2513bbc07a7f39e239fe90e239fe8f5, 0x2513bbc0578a17c23b14f8823b14f6f, 0x2513bbc0578a17c23b14f8823b14f6f, 0x2513bbc052215a323b37bbe23b37ba5]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 77 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 13 = true := by decide +kernel
private theorem tested : checkRange 0 test 77 = true :=
  (checked_append 0 test 32 45 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 29 part32 (checked_append 48 test 16 13 part48 part64)))

theorem physical : PhysicalRow 77 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 77 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 77 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row77

namespace Row78

noncomputable def bounds : Array (Array Nat) := #[
  #[0x2513bbc290d42a1190dc157190dc13e, 0x2513bbc28e94da018b2486218b24849, 0x2513bbc2802c7f31793cb8d1793cb74, 0x2513bbc28ab767f1848163f18481626, 0x2513bbc28cab3111890b7af1890b796, 0x2513bbc293ae85f192c6bec192c6bd3, 0x2513bbc288ba88b182790531827903a, 0x24cbb0a286d9b2817cd3bb017cd3b97, 0x2513bbc2953d8c519217b3219217b19, 0x2513bbc28d2a2521824cc741824cc5b, 0x2513bbc28fe8d3e18a845cc18a845b3, 0x2513bbc286a61f117d37a6d17d37a54, 0x24cbb0a2773301216c8f73c16c8f723, 0x2513bbc100041770a183e330a183e1a, 0x2513bbc0eab3f3b0984567d09845664, 0x2513bbc0e5e3472098fda47098fda2e],
  #[0x2513bbc0fe9a5560a6fdfec0a6fdfd3, 0x2513bbc0e12de6409a633b209a63399, 0x2513bbc0df6fe090932ef2c0932ef13, 0x24cbb0a0f95bf860a21f6c40a21f6ab, 0x2513bbc0e726d77090fb4ef090fb4d6, 0x2513bbc0e93c055091d04a1091d0488, 0x2513bbc0ebea6e70981cb830981cb6a, 0x23e80110d1fc5d808a22c8308a22c6a, 0x2513bbc0a632ffe056b6a92056b6a79, 0x2513bbc0b9ccd280626a8c50626a8ac, 0x2513bbc096994da04ef5d3c04ef5d23, 0x2513bbc081e919904320b5204320b39, 0x2513bbc06bd55240afee7e90afee7d0, 0x2513bbc0739c7030b73ae160b73adfd, 0x2513bbc0738f4b40b298df70b298dde, 0x2513bbc07b5fd670b1b47070b1b46ee],
  #[0x2513bbc064156cd0b50afae0b50af95, 0x2513bbc05ca298a0b5d858c0b5d8573, 0x2513bbc04af239f0b76f2840b76f26b, 0x2513bbc07758a770b5f75b50b5f759c, 0x2513bbc0634f0f30b9046de0b9046c5, 0x2513bbc05e5e2770b31282d0b312814, 0x2513bbc061eb2b60b7f30430b7f302a, 0x2513bbc1084db830bbbbb790bbbbb60, 0x2513bbc1013d6de0b21451c0b214503, 0x2513bbc11ebefc80c4c89690c4c8950, 0x2513bbc0fecc1820b6ef20c0b6ef1f3, 0x2513bbc106be4780b79a7eb0b79a7d2, 0x2513bbc1126dbbb0c0df0c80c0df0af, 0x24cbb0a0f5c99080ae1d6480ae1d62f, 0x2513bbc11a92ece0cd8216c0cd82153, 0x2513bbc10c4cec60c05ac1e0c05ac05],
  #[0x2513bbc1192b0c80c71f17a0c71f161, 0x2513bbc10cea42b0c4dacbb0c4daca2, 0x2513bbc11cbe7320d048c360d048c1d, 0x23e8011122ba02d0cd1c6b30cd1c69a, 0x1966580106e3a6f0b9632450b96322c, 0x2513bbc0569e17802bed40f02bed3f6, 0x2513bbc0328b711019dd0c7019dd0ae, 0x2513bbc064c9b3d0349c2fc0349c2e3, 0x2513bbc04d8328d027a36d9027a36c0, 0x2513bbc03d2d81201f3039001f30377, 0x24cbb0a071f40f9039ef06e039ef055, 0x2513bbc00093db9000688c3000688aa, 0x2513bbc031944da018e55a3018e558a, 0x2513bbc0266740c0156f1510156f138, 0x2513bbc00f1e74a008d35df008d35c6, 0x23e80110256cd46012b68e7012b68ce],
  #[0x210b5bb025616fe012b1ff0012b1fd7, 0x24cbb0a036dd9ea01eaee7901eaee60, 0x2513bbc170fb4f012d6901712d68ffe, 0x2513bbc184ba63312dacea312dace8a, 0x2513bbc1744c92a13392bdb13392bc2, 0x2513bbc170761e113b376ab13b37692, 0x2513bbc18ad688d13be8d1613be8cfd, 0x2513bbc0578a17c23b14f8823b14f6f, 0x2513bbc091479292391424f23914236, 0x2513bbc05b57c5623afaf7b23afaf62, 0x2513bbc07d1dfdf239e4cfe239e4ce5, 0x2513bbc091479292391424f23914236, 0x2513bbc09449005238f1965238f194c, 0x2513bbc0be7a3db236bf567236bf54e]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 78 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 14 = true := by decide +kernel
private theorem tested : checkRange 0 test 78 = true :=
  (checked_append 0 test 32 46 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 30 part32 (checked_append 48 test 16 14 part48 part64)))

theorem physical : PhysicalRow 78 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 78 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 78 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row78

namespace Row79

noncomputable def bounds : Array (Array Nat) := #[
  #[0x24cbb0a2953cfc019a3cdd019a3cdb7, 0x24cbb0a2923841b1946228c19462273, 0x24cbb0a288be88b182eaf8d182eaf74, 0x24cbb0a29161de418eb21a718eb218e, 0x24cbb0a2921ba92191b0b84191b0b6b, 0x24cbb0a2960616a19c1a5f319c1a5da, 0x24cbb0a2909b48b18b7302918b73010, 0x2483a5828dda444185b468f185b4676, 0x24cbb0a2988818219b9f49d19b9f484, 0x24cbb0a291e00f418bd466f18bd4656, 0x24cbb0a2954dd10193792ff193792e6, 0x24cbb0a28cf6cec1868efe41868efcb, 0x2483a58281c9195175a455b175a4542, 0x24cbb0a1198104b0af63f2c0af63f13, 0x24cbb0a1042f2190a631a460a631a2d, 0x24cbb0a0fd103280a5bfced0a5bfcd4],
  #[0x24cbb0a1179a4370b4b33670b4b334e, 0x24cbb0a0f870ca00a75d51b0a75d502, 0x24cbb0a0f93e9e70a166e8c0a166e73, 0x2483a58113e56a00b0695fd0b0695e4, 0x24cbb0a1036514509fef06a09fef051, 0x24cbb0a10394bf30a002d860a002d6d, 0x24cbb0a1052def30a60deb10a60de98, 0x239ff5f0ea3e7a409753ad109753ab8, 0x24cbb0a0aa0d5160581f4540581f43b, 0x24cbb0a0bf33fa9064918760649185d, 0x24cbb0a099f5ff50507d7e90507d7d0, 0x24cbb0a083b8646043f88b1043f8898, 0x24cbb0a08d96de40b2504ad0b250494, 0x24cbb0a0a4cc7680bbda28b0bbda272, 0x24cbb0a096f1dca0b59d8d40b59d8bb, 0x24cbb0a0a5c3dfd0b549bbd0b549ba4],
  #[0x24cbb0a073bd2380b4c90540b4c903b, 0x24cbb0a082ebd020b867e8e0b867e75, 0x24cbb0a0667214c0b7f2ed90b7f2ec0, 0x24cbb0a0a33019e0b96949f0b969486, 0x24cbb0a08d0e7930bb832660bb8324d, 0x24cbb0a07b179d30b3bdf650b3bdf4c, 0x24cbb0a091b55530baefcc70baefcae, 0x24cbb0a0ef54f780ad713c20ad713a9, 0x24cbb0a0e740c560a3f58760a3f585d, 0x24cbb0a10428cca0b61f8e10b61f8c8, 0x24cbb0a0e68588d0a90b0cf0a90b0b6, 0x24cbb0a0ecc62060a8a350e0a8a34f5, 0x24cbb0a0f9115ab0b2415290b241510, 0x2483a580dc3bf7509f844e909f844d0, 0x24cbb0a103142fa0bfb841d0bfb8404, 0x24cbb0a0f4456bc0b28f84e0b28f835],
  #[0x24cbb0a1007610e0b89f2b50b89f29c, 0x24cbb0a0f517b740b686b160b686afd, 0x24cbb0a106655a80c2b1ed30c2b1eba, 0x239ff5f109426550be2df020be2dee9, 0x191e4ce0ed3c63a0aa8658f0aa86576, 0x24cbb0a058bc18b02c8bcfa02c8bce1, 0x24cbb0a0344895301a40b7701a40b5e, 0x24cbb0a06a0273f0364b2190364b200, 0x24cbb0a050d8832028991cc028991b3, 0x24cbb0a03ea03d501fa6f8801fa6f6f, 0x2483a58075cf1c203af862a03af8611, 0x24cbb0a0000003e0000000d00000000, 0x24cbb0a031b7296018ed0af018ed096, 0x24cbb0a02a0cb29016cfe6d016cfe54, 0x24cbb0a010735f40091c14e0091c135, 0x239ff5f0254cfb1012b1ff0012b1fd7],
  #[0x20c35090255f2a1012b68e7012b68ce, 0x2483a5803baada6020211e3020211ca, 0x24cbb0a17dbaf211299700012996fe7, 0x24cbb0a195d206a12afecae12afec95, 0x24cbb0a1854b6b613177add13177ac4, 0x24cbb0a182ba8551387235f13872346, 0x24cbb0a19fc604413a58a2513a58a0c, 0x24cbb0a0578a17c23b14f8823b14f6f, 0x24cbb0a071906ea23a4d55123a4d538, 0x24cbb0a04abdbc423b6349d23b63484, 0x24cbb0a071b431a23a4d08723a4d06e, 0x24cbb0a071b431a23a4d08723a4d06e, 0x24cbb0a0696f99223a926c323a926aa, 0x24cbb0a0a0ab5102385de792385de60, 0x24cbb0a04abdbc423b6349d23b63484]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 79 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 15 = true := by decide +kernel
private theorem tested : checkRange 0 test 79 = true :=
  (checked_append 0 test 32 47 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 31 part32 (checked_append 48 test 16 15 part48 part64)))

theorem physical : PhysicalRow 79 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 79 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 79 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row79

namespace Row80

noncomputable def bounds : Array (Array Nat) := #[
  #[0x24cbb0a28f6e2261978e2981978e27f, 0x24cbb0a2918e3011926112f19261116, 0x24cbb0a2818fe251804437218044359, 0x24cbb0a2893c44218c1304018c13027, 0x24cbb0a28db895018f77ebd18f77ea4, 0x24cbb0a29415b1e19a52c1119a52bf8, 0x24cbb0a2884078a188c1e3a188c1e21, 0x2483a5828ab19791839c2011839c1e8, 0x24cbb0a294c741a1998cc371998cc1e, 0x24cbb0a29110ab318a6888c18a68873, 0x24cbb0a28f841071915f7821915f769, 0x24cbb0a28a0d451184c5209184c51f0, 0x2483a5827a59ee41736eed51736eebc, 0x24cbb0a0fce9c0109ffc79309ffc77a, 0x24cbb0a0ec20ab409884cb509884c9c, 0x24cbb0a0e3e6fde0979553009795517],
  #[0x24cbb0a0fdb558f0a64a2970a64a27e, 0x24cbb0a0e46004c09b4aebe09b4aea5, 0x24cbb0a0e1c19190946e7c70946e7ae, 0x2483a580fdcd3050a3eef040a3eeeeb, 0x24cbb0a0e97e24d09222bc409222bab, 0x24cbb0a0e80fa33091299730912995a, 0x24cbb0a0ea7e96f097dcdd4097dcdbb, 0x239ff5f0d38e73308a9222308a9220a, 0x24cbb0a0ba9007106185b0c06185af3, 0x24cbb0a0cfe4d3106d7faa806d7fa8f, 0x24cbb0a0aff989805b25d8305b25d6a, 0x24cbb0a099d6d0c04f8537b04f85362, 0x24cbb0a07bd5a130a9da68c0a9da673, 0x24cbb0a089c2ccd0b2c2a290b2c2a10, 0x24cbb0a0814d9a80ac712280ac7120f, 0x24cbb0a08cf331d0abcb2840abcb26b],
  #[0x24cbb0a06aef2390ade7d420ade7d29, 0x24cbb0a06eb12400b1273740b12735b, 0x24cbb0a05b92c1e0b2aa3e70b2aa3ce, 0x24cbb0a08911d640aff68190aff6800, 0x24cbb0a07427bda0b38e98e0b38e975, 0x24cbb0a06d5cb360acdb2390acdb220, 0x24cbb0a077f9a050b35b9570b35b93e, 0x24cbb0a0f7a46020b7f75bf0b7f75a6, 0x24cbb0a0f2b4bb20afd33830afd336a, 0x24cbb0a10bcff310c132fda0c132fc1, 0x24cbb0a0ed60d5a0b4089df0b4089c6, 0x24cbb0a0f3f31540b35dda50b35dd8c, 0x24cbb0a102b21d80bdd4b910bdd4b78, 0x2483a580e7b1a920abd83c80abd83af, 0x24cbb0a10831c650c9c21400c9c2127, 0x24cbb0a0fae172a0be2bb650be2bb4c],
  #[0x24cbb0a103fce5a0c2581cb0c2581b2, 0x24cbb0a0fa617900c1293d40c1293bb, 0x24cbb0a10bd60520ce045bc0ce045a3, 0x239ff5f10ea07030c98cf660c98cf4d, 0x191e4ce0f517b740b686b160b686afd, 0x24cbb0a03e7977401fb452801fb450f, 0x24cbb0a019e06cd00dc3c8300dc3c6a, 0x24cbb0a04ae2033025effab025eff92, 0x24cbb0a031a1fc6018e55a3018e558a, 0x24cbb0a0275c5f401417c3201417c19, 0x2483a58056b704802b95e1d02b95e04, 0x24cbb0a01d879c5011563ee011563d5, 0x24cbb0a01f31bf701235a9a01235a81, 0x24cbb0a00c65f7f0063d9d50063d9bc, 0x24cbb0a00f73c68008d35df008d35c6, 0x239ff5f015ab0e800d6a4c800d6a4af],
  #[0x20c35090178145b00e7c3e600e7c3cd, 0x2483a5801aa03a700e2149a00e21481, 0x24cbb0a1785cfad1254edda1254edc1, 0x24cbb0a18e8f241126ce07d126ce064, 0x24cbb0a17eb40e812be41b912be41a0, 0x24cbb0a17de38f913415b3a13415b21, 0x24cbb0a198d59d21365c8581365c83f, 0x24cbb0a0618086223acf58423acf56b, 0x24cbb0a0650273423ab52e023ab52c7, 0x24cbb0a0650273323ab52e023ab52c7, 0x24cbb0a075b89cb23a2a1a123a2a188, 0x24cbb0a05b57c5623afaf7b23afaf62, 0x24cbb0a087840602397caa12397ca88, 0x24cbb0a09aac63c238a4477238a445e, 0x24cbb0a0563df1723b1da0123b1d9e8, 0x2483a580563223d23b1db3123b1db18]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 80 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 16 = true := by decide +kernel
private theorem tested : checkRange 0 test 80 = true :=
  (checked_append 0 test 32 48 (checked_append 0 test 16 16 part0 part16) (checked_append 32 test 16 32 part32 (checked_append 48 test 16 16 part48 part64)))

theorem physical : PhysicalRow 80 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 80 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 80 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row80

namespace Row81

noncomputable def bounds : Array (Array Nat) := #[
  #[0x23e8011292a9cb61a2ab6121a2ab5f9, 0x23e801129425c6419d605fe19d605e5, 0x23e801128988c4618ba47af18ba4796, 0x23e801128f1fee2197f0f51197f0f38, 0x23e80112920b0fc19a90e1719a90dfe, 0x23e80112959ed421a555d561a555d3d, 0x23e801128e58a4b194fc179194fc160, 0x239ff5f29031d1418fc198e18fc1975, 0x23e801129646bb11a594ad11a594ab8, 0x23e8011294a1b28196c3684196c366b, 0x23e80112934e3b319d852cf19d852b6, 0x23e801128fb79de190851ce190851b5, 0x239ff5f2840a3d518012d5e18012d45, 0x23e80110fcc1d0a0a193f410a193f28, 0x23e80110e8e051a0979872f09798716, 0x23e80110e272601098096840980966b],
  #[0x23e80110fc7b0d70a6875140a6874fb, 0x23e80110e015317099bbc78099bbc5f, 0x23e80110e1c19190946e7c70946e7ae, 0x239ff5f0f9da6f10a1c0d3e0a1c0d25, 0x23e80110e97e24d09222bc409222bab, 0x23e80110e6b63de091d0d0c091d0cf3, 0x23e80110ed18930099bed4b099bed32, 0x22bc4670d16f40308a2999708a2997e, 0x23e80110dc87dff074760fa074760e1, 0x23e80110f05869e08071a16080719fd, 0x23e80110cfe4d3106d7faa806d7fa8f, 0x23e80110ba9007106185b0c06185af3, 0x23e801109124f460a889d760a889d5d, 0x23e80110a4581810b3c3b220b3c3b09, 0x23e80110998f39b0ab08ec20ab08ea9, 0x23e80110a4fa7660ac1c7190ac1c700],
  #[0x23e801107aee9f00ac087100ac086f7, 0x23e8011088131600afad9e70afad9ce, 0x23e801106eb12400b1273740b12735b, 0x23e80110a1130460b1d03510b1d0338, 0x23e801108d8efc90b4144990b414480, 0x23e801107f0ffc40ac48cc80ac48caf, 0x23e801108ff42d00b527afd0b527ae4, 0x23e80110fd973360b541ba00b541b87, 0x23e80110f67b98f0adb6ae70adb6ace, 0x23e8011111763520beefb1d0beefb04, 0x23e80110f3319c60b1326c20b1326a9, 0x23e80110f7210bb0af5a0b90af5a0a0, 0x23e8011108689110bbf12e20bbf12c9, 0x239ff5f0eb5a0d10a95fd3b0a95fd22, 0x23e8011111e6ce90c83be200c83be07, 0x23e8011102c25e10bc9d5ce0bc9d5b5],
  #[0x23e801110a3308e0becf0af0becf096, 0x23e8011102bab200becdf390becdf20, 0x23e80111163f67a0cd9cae00cd9cac7, 0x22bc467116682f10c7b000f0c7afff6, 0x183a9d60f9f903a0b3c99ca0b3c99b1, 0x23e8011018f309800c7983f00c79826, 0x23e801100c738d40063d9d50063d9bc, 0x23e801102b174240170c7f00170c7d7, 0x23e8011010c56990091c14e0091c135, 0x23e8011000942c7000688c3000688aa, 0x239ff5f0351ba8c01a7bc2d01a7bc14, 0x23e801103eff6c801fe9b3a01fe9b21, 0x23e8011010cc63f009afa1e009afa05, 0x23e801101a6263100dee40d00dee3f4, 0x23e8011031d864b018f3070018f3057, 0x22bc46701a3ddef00dc3c8300dc3c6a],
  #[0x1fdfa10019e06cd00dc3c8300dc3c6a, 0x239ff5f014ab90d00dc3c8300dc3c6a, 0x23e80111775341111996b9111996b78, 0x23e80111866e69411959b6d11959b54, 0x23e801117a2aac012052e9112052e78, 0x23e801117b0bc0e128017fe128017e5, 0x23e801118ff389c128cdf58128cdf3f, 0x23e801108534076239962d5239962bc, 0x23e801107d1dfe3239e4cfe239e4ce5, 0x23e80110563223c23b1db3223b1db19, 0x23e801104abdbc223b6349d23b63484, 0x23e801104abdbc223b6349d23b63484, 0x23e80110563223d23b1db3123b1db18, 0x23e8011065e7bf723aacee323aaceca, 0x23e8011071d7d0f23a4cbc123a4cba8, 0x239ff5f0650273223ab52e023ab52c7],
  #[0x239ff5f04abdbc223b6349d23b63484]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 81 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 16 = true := by decide +kernel
private theorem part80 : checkRange 80 test 1 = true := by decide +kernel
private theorem tested : checkRange 0 test 81 = true :=
  (checked_append 0 test 48 33 (checked_append 0 test 16 32 part0 (checked_append 16 test 16 16 part16 part32)) (checked_append 48 test 16 17 part48 (checked_append 64 test 16 1 part64 part80)))

theorem physical : PhysicalRow 81 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 81 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 81 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row81

namespace Row82

noncomputable def bounds : Array (Array Nat) := #[
  #[0x1f1904528fe203e1a853a0a1a8539f1, 0x1f190452957b1161a3c01301a3c0117, 0x1f19045289ea7b2191dfe06191dfded, 0x1f1904528d1d67819c9c96919c9c950, 0x1f190452913dd121a1189a81a11898f, 0x1f19045294fa4501aadc0421aadc029, 0x1f1904528c2607b19a9388719a9386e, 0x1ed0f932922626219607bbf19607ba6, 0x1f19045294a7dad1aa32cf91aa32ce0, 0x1f190452970b09b19bd742519bd740c, 0x1f190452915570a1a29f80e1a29f7f5, 0x1f19045291d65591966b7911966b778, 0x1ed0f93285d638c186111c8186111af, 0x1f190450e9c201b090804c7090804ae, 0x1f190450d7c202b087641d9087641c0, 0x1f190450d1a93d9087b9945087b992c],
  #[0x1f190450ed154a30968612a09686111, 0x1f190450d2b1a2208a6abb108a6ab98, 0x1f190450cf50ea4083b153d083b1524, 0x1ed0f930eaa816d0927d8ad0927d894, 0x1f190450d402b46080db24f080db236, 0x1f190450d1c021a0806f7080806f6ef, 0x1f190450d937ef408835510088354f7, 0x1ded49a0be9214e07956a3107956a18, 0x1f190450d6c37730726905c07269043, 0x1f190450e9ccd3807de95c707de95ae, 0x1f190450c9f941606afe41006afe3f7, 0x1f190450b5bc99c05f8931b05f89302, 0x1f1904507e725e60a233a020a2339e9, 0x1f19045082c4a1d0ab1cfaa0ab1cf91, 0x1f190450846198e0a5631f90a5631e0, 0x1f19045088e0a090a3cc6840a3cc66b],
  #[0x1f1904507c9f9570a90b00f0a90aff6, 0x1f19045073546bb0aaa24080aaa23ef, 0x1f1904506911e0f0ad571460ad5712d, 0x1f190450860b8810a95a5470a95a52e, 0x1f19045077b8a470ae11f7e0ae11f65, 0x1f190450760e4380a6c70ab0a6c7092, 0x1f19045074d110b0ad4569c0ad45683, 0x1f1904510911fb50bc9d6140bc9d5fb, 0x1f19045102c8f8d0b5062090b5061f0, 0x1f1904511ffb8410c7dd3aa0c7dd391, 0x1f190450fff9e720ba1af690ba1af50, 0x1f190451087ead20b9719e70b9719ce, 0x1f190451134dbab0c29c61b0c29c602, 0x1ed0f930f754d820b0899550b08993c, 0x1f1904511a84fe20cf3ca280cf3ca0f, 0x1f1904510cea42c0c4dacbb0c4daca2],
  #[0x1f1904511a468c00c9789be0c9789a5, 0x1f1904510d6c71d0c6c58080c6c57ef, 0x1f1904511c0821d0d3ebf620d3ebf49, 0x1ded49a12375fa00d0a02f40d0a02db, 0x136ba0910889b400bd0fd190bd0fd00, 0x1f19045019e06cc00dc3c8300dc3c6a, 0x1f1904500f73c68008d35df008d35c6, 0x1f1904502c47aac01a706b601a7069d, 0x1f190450169593500e7c3e500e7c3cc, 0x1f19045008f12760063d9d50063d9bc, 0x1ed0f93035fff6b01c3eb2d01c3eb14, 0x1f1904503ddc08f01f11e2401f11e0b, 0x1f1904500c65f7f0063d9d50063d9bc, 0x1f19045022749f9013493d6013493bd, 0x1f1904503336335019fd969019fd950, 0x1ded49a0190fa7f00c88d5e00c88d45],
  #[0x1b10a440190760f00c7983e00c79825, 0x1ed0f9301f94647014da5a5014da58c, 0x1f19045176f8dc7116bd2be116bd2a5, 0x1f1904518983edf117236561172363d, 0x1f1904517b5d70511ce0bc411ce0bab, 0x1f1904517e910281261c6f01261c6d7, 0x1f190451964e422126f07fd126f07e4, 0x1f190450650273223ab52e023ab52c7, 0x1f190450616ba3123acf7e823acf7cf, 0x1f190450618086223acf58423acf56b, 0x1f190450888c0222397376b23973752, 0x1f190450578a17c23b14f8823b14f6f, 0x1f1904508534071239962d4239962bb, 0x1f1904509449006238f1964238f194b, 0x1f1904507a3cf7d239ff2a0239ff287, 0x1ed0f930850670223996a02239969e9],
  #[0x1ed0f930578a17c23b14f8823b14f6f, 0x1ded49a0578a17c23b14f8823b14f6f]
]

noncomputable def entry (b : Nat) : PairEntry :=
  fromPacked 82 (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)
noncomputable def test (b : Nat) := (entry b).integerCheck

private theorem part0 : checkRange 0 test 16 = true := by decide +kernel
private theorem part16 : checkRange 16 test 16 = true := by decide +kernel
private theorem part32 : checkRange 32 test 16 = true := by decide +kernel
private theorem part48 : checkRange 48 test 16 = true := by decide +kernel
private theorem part64 : checkRange 64 test 16 = true := by decide +kernel
private theorem part80 : checkRange 80 test 2 = true := by decide +kernel
private theorem tested : checkRange 0 test 82 = true :=
  (checked_append 0 test 48 34 (checked_append 0 test 16 32 part0 (checked_append 16 test 16 16 part16 part32)) (checked_append 48 test 16 18 part48 (checked_append 64 test 16 2 part64 part80)))

theorem physical : PhysicalRow 82 := by
  intro b hb
  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)
  change labelsPhysical 82 (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) 82 at h
  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rwa [idb] at h
#print axioms physical
end Row82

theorem rows72To83 : RowRange 72 11 :=
  (join_rows 72 8 3 (join_rows 72 4 4 (join_rows 72 2 2 (join_rows 72 1 1 (singleton_row 72 Row72.physical) (singleton_row 73 Row73.physical)) (join_rows 74 1 1 (singleton_row 74 Row74.physical) (singleton_row 75 Row75.physical))) (join_rows 76 2 2 (join_rows 76 1 1 (singleton_row 76 Row76.physical) (singleton_row 77 Row77.physical)) (join_rows 78 1 1 (singleton_row 78 Row78.physical) (singleton_row 79 Row79.physical)))) (join_rows 80 2 1 (join_rows 80 1 1 (singleton_row 80 Row80.physical) (singleton_row 81 Row81.physical)) (singleton_row 82 Row82.physical)))

#print axioms rows72To83
run_cmd do
  for n in #[``Row72.physical, ``Row73.physical, ``Row74.physical, ``Row75.physical, ``Row76.physical, ``Row77.physical, ``Row78.physical, ``Row79.physical, ``Row80.physical, ``Row81.physical, ``Row82.physical] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
