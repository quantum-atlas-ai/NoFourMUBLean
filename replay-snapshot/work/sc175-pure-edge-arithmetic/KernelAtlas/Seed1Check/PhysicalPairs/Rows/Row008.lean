import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row008

private def oHint (j : Nat) : Nat := (if j < 288 then (if j < 266 then (if j < 123 then (if j < 116 then (if j = 115 then 0xc95d9ad18feb40141f03ba1b71fae436b40 else 0) else (if j < 117 then (if j = 116 then 0xcd5f4b8981ef80138af7bd5a00ef083df4d else 0) else (if j = 117 then 0xc1200a6994d9c0152f1aba19324aea43b15 else 0))) else (if j < 202 then (if j < 195 then (if j = 123 then 0xc7deda419bea00145b0ebddad1cadd36f4d else 0) else (if j = 195 then 0xb512001ede78e425b781806f2a7a5600628 else 0)) else (if j < 203 then (if j = 202 then 0xa751b0069d8aa4f65f4b8b6a0b6a66099da else 0) else (if j = 203 then 0xa194d006999323c72f0e8ca82ada501b9e2 else 0)))) else (if j < 269 then (if j < 267 then (if j = 266 then 0xba920156d86b64c4cba176f23a1e5b00631 else 0) else (if j < 268 then (if j = 267 then 0xbfd2323ad56863c4739e713239b26700657 else 0) else (if j = 268 then 0xb7d1c11ebf79e464fb8981aeda66770060d else 0))) else (if j < 286 then (if j < 271 then (if j = 269 then 0xb2d1815eaf6fa55573837d2dbaf27500611 else 0) else (if j = 271 then 0xbb535142d270a35573847a6f5a066b00646 else 0)) else (if j < 287 then (if j = 286 then 0xab934006a790e3c62b4a8e2aaabe700ddd4 else 0) else (if j = 287 then 0xb191e092a381a465e36f86ab3b2284005f6 else 0))))) else (if j < 447 then (if j < 443 then (if j < 289 then (if j = 288 then 0xadd3d006ba86a3b63b5b87ec8a8a5f0c1f6 else 0) else (if j < 290 then (if j = 289 then 0xa21220067794a4d6a73a8f67bbd6760edad else 0) else (if j = 290 then 0xb451e176977964f53f83832c6afa94005ed else 0))) else (if j < 445 then (if j < 444 then (if j = 443 then 0xa5b23740c3e361cc80b69fd227c3ff624f7 else 0) else (if j = 444 then 0xa2b3b7bcbaed1e9d4c7ab24f9757ff674de else 0)) else (if j < 446 then (if j = 445 then 0xa57297ecaee71dfca0c5a6d1d753ff668ec else 0) else (if j = 446 then 0xa5f1981478e9df1cbccda052b773ff650f5 else 0)))) else (if j < 503 then (if j < 456 then (if j < 448 then (if j = 447 then 0xa0f2e71cd8eee03c649ea05047a3ff68901 else 0) else (if j = 448 then 0xa03377b49df49e0d1c90a79007c3ff67ce5 else 0)) else (if j < 457 then (if j = 456 then 0xa132d7fca7f31c0c7cc1a210d75fff6b8f9 else 0) else (if j = 457 then 0xa1740790bfeb1e0d04a3a9506807ff654d2 else 0))) else (if j < 505 then (if j < 504 then (if j = 503 then 0xa92fc77c88e2e26bf4fe8e54e7c3ff61115 else 0) else (if j = 504 then 0xa4b0c76c9ceca0abdce8905347abff6611a else 0)) else (if j < 506 then (if j = 505 then 0xa4b1d740a2e761ac7ccb9692d84bff60cf4 else 0) else (if j = 506 then 0xa4f25718c6e2a19c3cd59612e85fff610f0 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 436 then (if j < 204 then (if j < 25 then (if j < 15 then (if j < 12 then (if j < 11 then (if j = 10 then 0x8000171e646a61c82201a26046264064a1f else 0) else (if j = 11 then 0x8000174e4b6aa1f8e1db9f20f60a4567219 else 0)) else (if j < 13 then (if j = 12 then 0x800017420775e0f8f2019e1f25f25569e24 else 0) else (if j < 14 then (if j = 13 then 0x8000165e028322086a1b9f1d26665e6961c else 0) else (if j = 14 then 0x800017ba8e69a0281dcea8a1d5ea396160f else 0)))) else (if j < 19 then (if j < 16 then (if j = 15 then 0x800017123a7e20c85de1a55ec62e5765e0c else 0) else (if j < 18 then (if j = 16 then 0x8000180a46701e4855f9a760859a4664624 else 0) else (if j = 18 then 0x800014f9537a2b99b664909727ca9d67a23 else 0))) else (if j < 20 then (if j = 19 then 0x80001495b67eabd9aa03871787d6a272211 else 0) else (if j < 23 then (if j = 20 then 0x800014c1bb77abd9322d8b1737aaa56de20 else 0) else (if j = 23 then 0x800014a5e68ba978b1ff82d74802a073218 else 0))))) else (if j < 104 then (if j < 85 then (if j < 83 then (if j = 25 then 0x80001591e87f680915f0835857ba967461d else 0) else (if j < 84 then (if j = 83 then 0x800016e27a62640839f09d61966a3b63617 else 0) else (if j = 84 then 0x800016c22b686548cdf593a086824f68a20 else 0))) else (if j < 86 then (if j = 85 then 0x8000177a5569a378c1ba9aa21642486560f else 0) else (if j < 87 then (if j = 86 then 0x800018325b639fe875e8a362259a4063625 else 0) else (if j = 87 then 0x800018c63f761d68e5a593e1a61e347161b else 0)))) else (if j < 111 then (if j < 108 then (if j = 104 then 0x8038f7c1dbf39554b1f55d23bffd12645a8 else 0) else (if j < 110 then (if j = 108 then 0x800014ddef812b4911dc819807cead73613 else 0) else (if j = 110 then 0x800016119780e818ca2d83d867e6946de2b else 0))) else (if j < 172 then (if j = 111 then 0x800015c1fd85a7a84ded8018b7d29d72a20 else 0) else (if j < 199 then (if j = 172 then 0x8003ac7a3e006b55668d6929234e75732ac else 0) else (if j = 199 then 0x803894cd6a5860dffe016a96e625ede51e4 else 0)))))) else (if j < 421 then (if j < 372 then (if j < 264 then (if j < 248 then (if j = 204 then 0x80369595614ddfbffe14655886c1edd9de5 else 0) else (if j = 248 then 0x803ffe3c45bb66d76900ea08d9e27589cc8 else 0)) else (if j < 335 then (if j = 264 then 0x80392ffd4b5fa493b5fece4eca3243890e9 else 0) else (if j < 336 then (if j = 335 then 0x800017963585c26e860e98a5876978911a9 else 0) else (if j = 336 then 0x800346a61292c01ece4e96a5575d988adaf else 0)))) else (if j < 375 then (if j < 373 then (if j = 372 then 0x803b94ce1b9bdbcffc85b8da373ed23bdf6 else 0) else (if j < 374 then (if j = 373 then 0x803fc499feaadaeffc83bd18b7370938dd8 else 0) else (if j = 374 then 0x803824224b901b8ffcb2b099e78abe465f3 else 0))) else (if j < 415 then (if j = 375 then 0x803fb522429c986ffc7bb998672b0d37ded else 0) else (if j < 420 then (if j = 415 then 0x803ff41daba75a096ac1e2db7845ee890a5 else 0) else (if j = 420 then 0x80001a4e46919d1539b5a6678626d45fd1b else 0))))) else (if j < 430 then (if j < 427 then (if j < 424 then (if j = 421 then 0x80001942778ad3184dc0a4e7762ecb5e12e else 0) else (if j < 426 then (if j = 424 then 0x800018eac587abf4d0f8b52917f6b832d24 else 0) else (if j = 426 then 0x8000191e9c91e92538fdb1e957e2ac32d3c else 0))) else (if j < 428 then (if j = 427 then 0x8000199ea19ba9f454deb52967d2c32d930 else 0) else (if j < 429 then (if j = 428 then 0x80001912a39ca8d3f123b3299792b934133 else 0) else (if j = 429 then 0x8000190a8a85ea65e108b028a812a73513f else 0)))) else (if j < 433 then (if j < 431 then (if j = 430 then 0x8000199a878f6af520e8b3a8c80abf2f930 else 0) else (if j < 432 then (if j = 431 then 0x800018ba6b9c6904d936ade917aab636544 else 0) else (if j = 432 then 0x800019666191a825f907ade8c80aa333d51 else 0))) else (if j < 434 then (if j = 433 then 0x800019065c8b6795b156ac2847d29f3c14f else 0) else (if j < 435 then (if j = 434 then 0x800019ca559327f5252cb02857e2b334d43 else 0) else (if j = 435 then 0x80001952269168060944aaa7f7f6a538d58 else 0))))))) else (if j < 618 then (if j < 455 then (if j < 449 then (if j < 438 then (if j < 437 then (if j = 436 then 0x800018ee63aaa664214eada99762b73694c else 0) else (if j = 437 then 0x800018aa55a3a5956545a9e99796a137d5f else 0)) else (if j < 439 then (if j = 438 then 0x8000193225a865a50955a9a8d796ae37960 else 0) else (if j < 442 then (if j = 439 then 0x800018be319ea5f5397ba7e8878ea43e55e else 0) else (if j = 442 then 0x803d545236a7183ffc99b598574f0b40dd2 else 0)))) else (if j < 452 then (if j < 450 then (if j = 449 then 0x803ff5e5efaed8dc4d3eb318d77f1a3fdb9 else 0) else (if j < 451 then (if j = 450 then 0x803ff4ba4ba618afa879b358f78b28365d0 else 0) else (if j = 451 then 0x803ff4c1f3af5a0e0100b658679b193d1bb else 0))) else (if j < 453 then (if j = 452 then 0x803ff5560ca79beeb494b55a377f0a341dd else 0) else (if j < 454 then (if j = 453 then 0x803ff4b5f4a29bedfd17ba98479ef53b9d5 else 0) else (if j = 454 then 0x803ff5623da315bd7926b297478722409cb else 0))))) else (if j < 540 then (if j < 537 then (if j < 512 then (if j = 455 then 0x803ff56e1eb0d5bc2561ac9837e734419a4 else 0) else (if j < 536 then (if j = 512 then 0x8039a50fc1695d7b58ac6f3ff57d9f4722f else 0) else (if j = 536 then 0x803ff1a643a85bc942a4cd534805ec57e50 else 0))) else (if j < 538 then (if j = 537 then 0x80001a366a8fd119cd4798e868ad4f9015c else 0) else (if j < 539 then (if j = 538 then 0x80001946348c9719757b9a66f8716c8d56a else 0) else (if j = 539 then 0x8000190a1ba017894d589f6618b15d8e95e else 0)))) else (if j < 556 then (if j < 541 then (if j = 540 then 0x8000190e659dd4f941419ce718ed538dd56 else 0) else (if j < 542 then (if j = 541 then 0x800018adfe98d9098d819ea57875728f162 else 0) else (if j = 542 then 0x8000182a309eda792959a02598a1688d162 else 0))) else (if j < 557 then (if j = 556 then 0x80001882358e5a29dd5a9e66685d6a8dd66 else 0) else (if j < 559 then (if j = 557 then 0x800018666d965519bd619be6d8cd638f550 else 0) else (if j = 559 then 0x80001766519d5989d155a0a5c8ad6a8f150 else 0)))))) else (if j < 677 then (if j < 641 then (if j < 638 then (if j < 636 then (if j = 618 then 0x8000192a2d599c87468aa2ebc3aa0153a7e else 0) else (if j = 636 then 0x8035360e1f4e3ff7b9409c5623eb96729ce else 0)) else (if j < 639 then (if j = 638 then 0x803446261a4dbff7c13d9656647f84705d9 else 0) else (if j < 640 then (if j = 639 then 0x803495de1c47fff8154e98d6a4737a711d3 else 0) else (if j = 640 then 0x8035a685e64f3ff8a11e97561437a96f5cd else 0)))) else (if j < 673 then (if j < 645 then (if j = 641 then 0x803665f5f550fff8a12b9ed613cba6711c5 else 0) else (if j < 671 then (if j = 645 then 0x803576ba07453ff7b95295964413a3729d2 else 0) else (if j = 671 then 0x803ff86d6c903118291c516b79b22938a87 else 0))) else (if j < 674 then (if j = 673 then 0x80001d7282282154c63ddd21b416234fe0b else 0) else (if j < 676 then (if j = 674 then 0x80001b92943cdf454e4bd322a4361a52e1b else 0) else (if j = 676 then 0x80001a7e90411df64a58caa2848e1853228 else 0))))) else (if j < 707 then (if j < 683 then (if j < 679 then (if j = 677 then 0x80001ce693295f54fe5cdbe224021b4e61c else 0) else (if j < 680 then (if j = 679 then 0x80001c727b2ae0d59a4bd46184462b50a1b else 0) else (if j = 680 then 0x80001e6a8213a1349263e0a183c62d4ba1c else 0))) else (if j < 684 then (if j = 683 then 0x80001b1e91405f05665bcfe274122352a2a else 0) else (if j < 685 then (if j = 684 then 0x80013ffe560124246652e02083da404ce0f else 0) else (if j = 685 then 0x80001b7e7a36dff5ce58cee1b4422d51a29 else 0)))) else (if j < 715 then (if j < 713 then (if j = 707 then 0x803555b61e573ff7b933a0d5b393a0745c9 else 0) else (if j < 714 then (if j = 713 then 0x80001f2a72116403aa5ae0e1136a464c61c else 0) else (if j = 714 then 0x80082ffe350565f48e3dcfe024923f56a01 else 0))) else (if j < 716 then (if j = 715 then 0x80001bda7136dff54e6cd1e1c3ee344fa32 else 0) else (if j < 718 then (if j = 716 then 0x80001cb26f28e1556655d521640a384f620 else 0) else (if j = 718 then 0x80001df63f2022c4b670d86103b6494ce29 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 8 oHint uHint (8+k)) 768 7 := by
  decide +kernel


theorem checked : Rows 8 9 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row008

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
