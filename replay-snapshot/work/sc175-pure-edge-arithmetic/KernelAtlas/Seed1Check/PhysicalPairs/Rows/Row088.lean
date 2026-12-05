import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row088

private def oHint (j : Nat) : Nat := (if j < 399 then (if j < 224 then (if j < 219 then (if j < 216 then (if j = 215 then 0x472c943bff855a23067346af63c62968331 else 0) else (if j < 218 then (if j = 216 then 0x476c33bbff7c1c9352804cec83ea096cb49 else 0) else (if j = 218 then 0x482ac437ff781ca3267b472cb432166c341 else 0))) else (if j < 220 then (if j = 219 then 0x496b04dfff841ad2b25a482c83fa2e6f72a else 0) else (if j < 221 then (if j = 220 then 0x45ac0493ff8c19b21a853f7163d2376831d else 0) else (if j = 221 then 0x422c237bff81dbb29eb34a2ff3c9fa6af3d else 0)))) else (if j < 227 then (if j < 225 then (if j = 224 then 0x43ebd427ff7c9b733e77466eb3e61966b4a else 0) else (if j < 226 then (if j = 225 then 0x3eabc2ffff731db342c54aaee3ddda6976b else 0) else (if j = 226 then 0x402d23f3ff88da226a9e403323ae1d62738 else 0))) else (if j < 228 then (if j = 227 then 0x432bf4dfff8b58e25a70423083b62e68f2e else 0) else (if j < 398 then (if j = 228 then 0x42eac3efff7edc2262ab4330240e0b69b3a else 0) else (if j = 398 then 0x6a7caee10e35596ffcd6e595c4a4f4d818c else 0))))) else (if j < 480 then (if j < 477 then (if j < 400 then (if j = 399 then 0x6b7e8ff1311c1cdffc9fe7536588dadcd7a else 0) else (if j < 401 then (if j = 400 then 0x62fc8fa9530edf3ffca0d9d6d5e8cad3198 else 0) else (if j = 401 then 0x66fbfffd5d16e12eec85d8944634ebda176 else 0))) else (if j < 478 then (if j = 477 then 0x67fd2f511e27dbfffcbbec55a4a0f2dbd68 else 0) else (if j < 479 then (if j = 478 then 0x653d0f5d241f5c7ffccbe556b514dad7d7e else 0) else (if j = 479 then 0x607e7ffce7395affb4a0e7147464e6ec16a else 0)))) else (if j < 483 then (if j < 481 then (if j = 480 then 0x5efcdfc112261e7ffc8add56e500dcde981 else 0) else (if j < 482 then (if j = 481 then 0x62bc8ebd0035196ffceee957e424ebd9d7d else 0) else (if j = 482 then 0x5bbbff2d06275cbffcd2e5d9344cdedb972 else 0))) else (if j < 485 then (if j < 484 then (if j = 483 then 0x603c3ffd2d1f1f7ed4b4db55b5acdfdf96b else 0) else (if j = 484 then 0x5bfd0ffd032a5d5f64afe5964498e6e7957 else 0)) else (if j < 486 then (if j = 485 then 0x57bddfc4d533db4ffcc1e3180434cce7978 else 0) else (if j = 486 then 0x5abe5f8ce536196ffcd2f0d703acdfe915a else 0))))))

private def uHint (j : Nat) : Nat := (if j < 432 then (if j < 266 then (if j < 160 then (if j < 143 then (if j < 134 then (if j < 129 then (if j < 128 then (if j = 103 then 0x8000186d8077d5d99ac4a31a788d9f81e05 else 0) else (if j = 128 then 0x803ff4771c9bdf55e1ea8abab5e9a163983 else 0)) else (if j < 130 then (if j = 129 then 0x803ff40b049f6215b1f08ab955c5a366d93 else 0) else (if j = 130 then 0x803ff48316a55ed512058a3b55d9a461d84 else 0))) else (if j < 138 then (if j < 135 then (if j = 134 then 0x803a57dbc28b180668fa5d3ff74dda5cd72 else 0) else (if j = 135 then 0x8038c74bb7845477913463fff711e15956c else 0)) else (if j < 142 then (if j = 138 then 0x803a676bce8f16e6a4fc5f3ff715df5c575 else 0) else (if j = 142 then 0x800018b551726a84630169e8090a6f4b9f8 else 0)))) else (if j < 154 then (if j < 152 then (if j < 151 then (if j = 143 then 0x800018d13f71abb42b0b6768893a73485f7 else 0) else (if j = 151 then 0x800019012d70e9949f196b28191a714a5f3 else 0)) else (if j < 153 then (if j = 152 then 0x803ff55ee2a0a0046e2b817925b1b7699a2 else 0) else (if j = 153 then 0x803ff4dad49f20f48e498137e589be6b9b0 else 0))) else (if j < 156 then (if j < 155 then (if j = 154 then 0x803ff61eb99a9ee38a877677958dd06f9c0 else 0) else (if j = 155 then 0x803ff5e2aca2611346747a76f581c66fdc4 else 0)) else (if j < 157 then (if j = 156 then 0x803ff78a7b981d11d6ff6ab53595e5765e3 else 0) else (if j < 158 then (if j = 157 then 0x803ff6cab59d1dd286a9733835b5d26f1ba else 0) else (if j = 158 then 0x803ff5a6d2a79f738651803915a9bc699a6 else 0)))))) else (if j < 193 then (if j < 164 then (if j < 162 then (if j < 161 then (if j = 160 then 0x803ff4fef39c9fd4ae3481f9e5b5b268d9b else 0) else (if j = 161 then 0x803ff642c1a020e2ce70773865a9bf6fdb9 else 0)) else (if j < 163 then (if j = 162 then 0x803ff606bea05fc2f6897937d59dc76e5bb else 0) else (if j = 163 then 0x803ff68ea2a4df923ea479b6f58dc0715c7 else 0))) else (if j < 190 then (if j < 172 then (if j = 164 then 0x803ff6c2939b20625eb874b5c561ba775e6 else 0) else (if j = 172 then 0x800e4eb20d006b54a6647521651ae48f1bd else 0)) else (if j < 192 then (if j = 190 then 0x8039775bc18655f7ccf660fff725df58179 else 0) else (if j = 192 then 0x8039a77faf8597e73d08617ff751d35b56c else 0)))) else (if j < 200 then (if j < 195 then (if j < 194 then (if j = 193 then 0x8038f703b98355c7f11c667ff701ce5a973 else 0) else (if j = 194 then 0x8039675fb17fd7d844e4637ff745cc58977 else 0)) else (if j < 197 then (if j = 195 then 0x803ff7d1fb3fe18c5de25ddb1a41a8b45ce else 0) else (if j = 197 then 0x800017bd527c6c84b2e06ca739126b49a05 else 0))) else (if j < 204 then (if j < 202 then (if j = 200 then 0x80001815317a2cb45f076be7c92e7345600 else 0) else (if j = 202 then 0x803ff769fb555ddcb1cc569b1991cfbb9d4 else 0)) else (if j < 238 then (if j = 204 then 0x800018e135732ae492fc6968594a7048def else 0) else (if j < 241 then (if j = 238 then 0x803e9a52c7b488400753799f864a687c639 else 0) else (if j = 241 then 0x803ff7022f63579627858ca20819985d69b else 0))))))) else (if j < 306 then (if j < 287 then (if j < 273 then (if j < 269 then (if j < 267 then (if j = 266 then 0x803ff9520433e31c21a060db3a918bad9e4 else 0) else (if j = 267 then 0x803ff8d1f23764fbf9b15cdd2ac587ab1d6 else 0)) else (if j < 271 then (if j = 269 then 0x803ff84a084022ac39af55dd2a51acb11d1 else 0) else (if j = 271 then 0x803ff7f5e03ea44c39d65a9d2a6997b25ca else 0))) else (if j < 280 then (if j < 276 then (if j = 273 then 0x8039150a4e7123bffc76381f28e9fda8e5c else 0) else (if j = 276 then 0x803aa56e2c7ae42ffc503adf98b1ebada56 else 0)) else (if j < 286 then (if j = 280 then 0x803ad516077f61dffc9c409e68a1e6b7235 else 0) else (if j = 286 then 0x803ff845e1585e1cb1a1599a5959bbbc9f1 else 0)))) else (if j < 293 then (if j < 289 then (if j < 288 then (if j = 287 then 0x803ff785e05360dc8dc2535d29b9bdb99d0 else 0) else (if j = 288 then 0x803ff859f4475ffc85b95dda29c5a8b99e6 else 0)) else (if j < 290 then (if j = 289 then 0x803ff7d5fa5edc8cc19f539b3925d6bede5 else 0) else (if j = 290 then 0x803ff899f24ea1bc4d80525da9e1b0b41e4 else 0))) else (if j < 300 then (if j < 299 then (if j = 293 then 0x803af456017e001ee7383336b64307964de else 0) else (if j = 299 then 0x8036e5360a80401dab3c43b3f63ef08e500 else 0)) else (if j < 302 then (if j = 300 then 0x8033d4e5f48ac01e2b1e48319612ea90120 else 0) else (if j < 305 then (if j = 302 then 0x803874e61c7ec01e23263fb30676ef950f7 else 0) else (if j = 305 then 0x8039e41de289401ddb7c4335f636fe8ccdc else 0)))))) else (if j < 348 then (if j < 312 then (if j < 309 then (if j < 308 then (if j = 306 then 0x802f6579f391001dab01532db622d28e14e else 0) else (if j = 308 then 0x8036648a4e751f8ffcc7439fb83e0ca9a3e else 0)) else (if j < 310 then (if j = 309 then 0x8038c47228759f8ffcf041de688dfbb6224 else 0) else (if j = 310 then 0x803924aa077b5d5ffd0f459d6871fbbe20c else 0))) else (if j < 334 then (if j < 333 then (if j = 312 then 0x803bf4cdea82e14ffcc4455e087dd8bfa1e else 0) else (if j = 333 then 0x803794d9ce89c01d9b6f42f4c622fc8bcfc else 0)) else (if j < 335 then (if j = 334 then 0x803ff435c982c02d6fc23839668f158c0a7 else 0) else (if j < 336 then (if j = 335 then 0x8033c5ddfb86c01cff334cf04666dc8d523 else 0) else (if j = 336 then 0x8031e585d58f001cd7595270e61ee08752b else 0))))) else (if j < 355 then (if j < 352 then (if j < 349 then (if j = 348 then 0x800f8652519a056ffd5f699e1712708164c else 0) else (if j = 349 then 0x800e163a5b9607dffd446ddde70a5982e51 else 0)) else (if j < 354 then (if j = 352 then 0x800a45fe52910c7ffd2571dd77324482254 else 0) else (if j = 354 then 0x8000165e6190c80ee58e79de670a2a7ce5d else 0))) else (if j < 358 then (if j < 357 then (if j = 355 then 0x8000166a3e8e0b2ead967f9e87221a7ea47 else 0) else (if j = 357 then 0x800016fa4e824aada5db84df373ded80a44 else 0)) else (if j < 377 then (if j = 358 then 0x800016b65d82089dedec811fb709ee7fa5b else 0) else (if j < 429 then (if j = 377 then 0x800019823d5be735563156a635faa06d66d else 0) else (if j = 429 then 0x80001639c66b192ab2c45b25f7420187a43 else 0)))))))) else (if j < 499 then (if j < 456 then (if j < 444 then (if j < 439 then (if j < 435 then (if j < 433 then (if j = 432 then 0x80001695a176d6ba6ed95967373e0587635 else 0) else (if j = 433 then 0x80001655a67395baeee155a8b70e0b82a44 else 0)) else (if j < 437 then (if j = 435 then 0x800016a9627b573aa2ec56a8e7260e83a31 else 0) else (if j = 437 then 0x80001645a981d3ba62eb57a8d712068423b else 0))) else (if j < 442 then (if j < 441 then (if j = 439 then 0x8000165d7486542a92f453ea96ee117f63e else 0) else (if j = 441 then 0x800016d24d868b2cc60586dff701f08063d else 0)) else (if j < 443 then (if j = 442 then 0x800016a6547fcb5dd1dc859fd719e684238 else 0) else (if j = 443 then 0x803ff709c5a49466bef064e065067f702e8 else 0)))) else (if j < 448 then (if j < 446 then (if j < 445 then (if j = 444 then 0x803ff6e9cbb68fb75acf66e44426a76cac0 else 0) else (if j = 445 then 0x803ff775ceac1016deeb646224ae956dad8 else 0)) else (if j < 447 then (if j = 446 then 0x803ff75585b05117e6dc6462b49e9b68edf else 0) else (if j = 447 then 0x803ff77db8b051970ecb69e104aea56bacc else 0))) else (if j < 451 then (if j < 450 then (if j = 448 then 0x803ff7498bbf0fb7deb76de2b432b2686c1 else 0) else (if j = 450 then 0x8000172a677a8abc5e268a603719c783e3e else 0)) else (if j < 454 then (if j = 451 then 0x800016e6437dcfdbee158aa02755cd8362a else 0) else (if j < 455 then (if j = 454 then 0x8000174e66728cfb924b8c206755a985a3a else 0) else (if j = 455 then 0x800017126c728e7bba338ca09749aa8862d else 0)))))) else (if j < 464 then (if j < 460 then (if j < 458 then (if j < 457 then (if j = 456 then 0x803ff801a1b78dc77ac86b21e47ab267ec7 else 0) else (if j = 457 then 0x803ff735c0b710d6d6d46d20c4869d6dacc else 0)) else (if j < 459 then (if j = 458 then 0x803ff91c9c8d228cd98d56f4790a7f275ff else 0) else (if j = 459 then 0x803ff9f4e48723bbfd4c5933688eac2b9eb else 0))) else (if j < 462 then (if j < 461 then (if j = 460 then 0x803ffa30b276291bad6f5bf6e7b2d426dc9 else 0) else (if j = 461 then 0x803ffa209b86e63c01625775d83ab629ddc else 0)) else (if j < 463 then (if j = 462 then 0x803ff964c17e646c1da25c75986a91299e4 else 0) else (if j = 463 then 0x803ffa70c680a53b6d705cf5881ab52cdc8 else 0)))) else (if j < 489 then (if j < 487 then (if j < 465 then (if j = 464 then 0x803ff948a17ae75c65955af69822a725de8 else 0) else (if j = 465 then 0x803ff9d07f75e91bddb05e3887b6b2275c6 else 0)) else (if j < 488 then (if j = 487 then 0x80001a8e6995aa33f0ff91679abe9e3e0fc else 0) else (if j = 488 then 0x80001a9a83926993e8fa90e80abaa23bcfb else 0))) else (if j < 493 then (if j < 490 then (if j = 489 then 0x80001a726e932984410090e7ea869f3d109 else 0) else (if j = 490 then 0x80001a3a6d91293491098e674a8e9d3f116 else 0)) else (if j < 495 then (if j = 493 then 0x80001a1e7d8c67e499268de70a729941d1c else 0) else (if j < 496 then (if j = 495 then 0x80001a626b93ea23dd1390a6eac2a43ed00 else 0) else (if j = 496 then 0x80001a06708ee87449398e664a9e9245913 else 0))))))) else (if j < 641 then (if j < 609 then (if j < 506 then (if j < 504 then (if j < 503 then (if j = 499 then 0x800019d65c8f2854c93b8de62a5a9046527 else 0) else (if j = 503 then 0x803ff75d7e9d162766fb61ded586726c30a else 0)) else (if j < 505 then (if j = 504 then 0x803ff7cd75a853479edc66df653298676ee else 0) else (if j = 505 then 0x803ff70983ad952752df6aded512896c2ee else 0))) else (if j < 509 then (if j < 508 then (if j = 506 then 0x803ff745b8a595a64af26b5d055a75712f4 else 0) else (if j = 508 then 0x803ffa18b27e24fc39755db5085eae285d5 else 0)) else (if j < 608 then (if j = 509 then 0x803ff98c6c72e89ca1b75fb7a7f6a6249d3 else 0) else (if j = 608 then 0x803905f99b4e3ff57e4f4e6935c7aa5f99d else 0)))) else (if j < 636 then (if j < 633 then (if j < 632 then (if j = 609 then 0x803756c9854b7ff5ea224da8c5f79261da9 else 0) else (if j = 632 then 0x803ff3023d8da74636d3a11869ce7e828fd else 0)) else (if j < 634 then (if j = 633 then 0x8000163aef9d9838cd5891586b7db28917f else 0) else (if j = 634 then 0x80001617169258b8d55b95580b49b887d82 else 0))) else (if j < 638 then (if j < 637 then (if j = 636 then 0x80001956334d236ad55896e6f5fa4c8dd35 else 0) else (if j = 637 then 0x8000192a1b54a1caf17095a6b60a3f8b152 else 0)) else (if j < 639 then (if j = 638 then 0x80001992533f27db090ba266958a5992908 else 0) else (if j < 640 then (if j = 639 then 0x800019b65541260add229ca6c5ae5a9410c else 0) else (if j = 640 then 0x80001992324922bb49499a6765c2458f92e else 0)))))) else (if j < 692 then (if j < 645 then (if j < 643 then (if j < 642 then (if j = 641 then 0x8000195a1b54e00ac58c8e273636438d150 else 0) else (if j = 642 then 0x8000191e0e541f0af1ae8c68164e398955d else 0)) else (if j < 644 then (if j = 643 then 0x8000190dff5a9e0ae1bd8b27764a3289973 else 0) else (if j = 644 then 0x800018cdf7599d3b01dc8928265e2a8657f else 0))) else (if j < 689 then (if j < 688 then (if j = 645 then 0x800019663544e40b2d549ca775ca408e12c else 0) else (if j = 688 then 0x8000159f1c9ad8893d3b99970b61b487580 else 0)) else (if j < 690 then (if j = 689 then 0x8000163f00a29669393495576ba5aa88581 else 0) else (if j < 691 then (if j = 690 then 0x8000161ed7a9d6e9254591d7abcdb08797c else 0) else (if j = 691 then 0x800015eef89bd7a9195f9297db85bd86582 else 0))))) else (if j < 703 then (if j < 695 then (if j < 693 then (if j = 692 then 0x8000168accac93a9a1419116ebe1af87987 else 0) else (if j = 693 then 0x8000160ee7a3164979499516eb85af8858b else 0)) else (if j < 696 then (if j = 695 then 0x800015e2b8bad519b92997d5dc09a985980 else 0) else (if j = 696 then 0x800015a2dea31809415f94973b85bc85d85 else 0))) else (if j < 709 then (if j < 704 then (if j = 703 then 0x800016a24abb5569796f9095cbc9b68759a else 0) else (if j = 704 then 0x800016863cc5d4f9a55694947c19b584198 else 0)) else (if j < 766 then (if j = 709 then 0x800018a9f5611bea95fa8127e6962e8818b else 0) else (if j < 778 then (if j = 766 then 0x803ff7f1fd1f9dde3e219d589bae112ea4a else 0) else (if j = 778 then 0x803ff7cdf4251ffdba1a9e973bde1134e37 else 0)))))))))

private theorem pass000 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 88 oHint uHint (88+k)) 688 7 := by
  decide +kernel


theorem checked : Rows 88 89 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row088

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
