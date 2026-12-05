import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row179

private def oHint (j : Nat) : Nat := (if j < 673 then (if j < 436 then (if j < 428 then (if j < 425 then (if j < 424 then (if j = 423 then 0xc7d0f817ff60f011e0fb5aec37ab6f4256d else 0) else (if j = 424 then 0xc651a78fff5ff001c9285cad475f7e4115f else 0)) else (if j < 426 then (if j = 425 then 0xc7d34803ff5b2ea29103536a48477740584 else 0) else (if j < 427 then (if j = 426 then 0xc8d3d7d7ff53f102a10257efb7276e4056c else 0) else (if j = 427 then 0xc9145807ff5731921d01526dc74b794856c else 0)))) else (if j < 431 then (if j < 429 then (if j = 428 then 0xcb5287dbff5d32a1391d5bafa6ef7a47144 else 0) else (if j < 430 then (if j = 429 then 0xc6d4e797ff52af72f51b562e577f733e576 else 0) else (if j = 430 then 0xc7d547cfff5530027d17516c77a38045575 else 0))) else (if j < 433 then (if j = 431 then 0xc795078bff5471d2192857f006ab8147157 else 0) else (if j < 434 then (if j = 433 then 0xcb1717b3ff477192c12d52f09757714215b else 0) else (if j = 434 then 0xcc186803ff43f202c92147ef07bb764816c else 0))))) else (if j < 447 then (if j < 444 then (if j < 443 then (if j = 436 then 0xcc9587cfff4ff411bd1d52f2368b7f49d48 else 0) else (if j = 443 then 0xcc19fffe0a59aab584756aa257dba685089 else 0)) else (if j < 445 then (if j = 444 then 0xc8d96ffe245beaa51c696d23d7538e840a6 else 0) else (if j < 446 then (if j = 445 then 0xca59dffe1c5968e500a06f2317b38987888 else 0) else (if j = 446 then 0xc9597ffe11562a6530947a22475b917f499 else 0)))) else (if j < 504 then (if j < 456 then (if j = 447 then 0xcc1b0ffe2354aa95a06868e367d39684096 else 0) else (if j < 503 then (if j = 456 then 0xcb5b1ffe2e50a9052ca173a3479f8183493 else 0) else (if j = 503 then 0xca5a5ffde753ea65bca675e0a7fb9d81c86 else 0))) else (if j < 506 then (if j = 504 then 0xcb5b3ffe0a4f6a35bc9774e1c7e3938008f else 0) else (if j < 672 then (if j = 506 then 0xcddc9ffdf951aa455cb66b208857a088c7d else 0) else (if j = 672 then 0x4c335ffcc45357ac157df092434da2cf560 else 0)))))) else (if j < 684 then (if j < 678 then (if j < 675 then (if j < 674 then (if j = 673 then 0x4f308eb0cb62581be592ffd2e2e9a5b6992 else 0) else (if j = 674 then 0x4732cf80e55b162c0d76ffd17295abc557f else 0)) else (if j < 676 then (if j = 675 then 0x45320ffc9d5c981c1d77fb53328589ca985 else 0) else (if j < 677 then (if j = 676 then 0x4b71effcde4cd88bc183eb94e301b9cb557 else 0) else (if j = 677 then 0x4e30cf3ce852583bd195ffd3e2adc1b7d71 else 0)))) else (if j < 681 then (if j < 679 then (if j = 678 then 0x52eecf1ca15d5adb7da4ffd622a1b6abd89 else 0) else (if j < 680 then (if j = 679 then 0x4cb07ffc9851da6bd196fb55a295a8bd16f else 0) else (if j = 680 then 0x516edf70da491a8b8da8ffd69285caad171 else 0))) else (if j < 682 then (if j = 681 then 0x4c2e9eccdd5b994b9595ffd5b259b3afd96 else 0) else (if j < 683 then (if j = 682 then 0x44b09ffcc053d8dbc97ff555b24d9fc6d7b else 0) else (if j = 683 then 0x46707f60fa50d7cbe183ffd4f211bebc976 else 0))))) else (if j < 715 then (if j < 687 then (if j < 685 then (if j = 684 then 0x56ad6ffc9d481deb15aef6d932adcaa6d77 else 0) else (if j < 686 then (if j = 685 then 0x4a2f7ffcc2471a8bc598f9975245b6bbd68 else 0) else (if j = 686 then 0x44adef38d35799dbb185ffd7a1b9a5b459b else 0))) else (if j < 713 then (if j = 687 then 0x412feffcdf4b18dbe57cf757a1b9afc616e else 0) else (if j < 714 then (if j = 713 then 0x512c9f04e84d5bdb39a4ffd86241c8a2590 else 0) else (if j = 714 then 0x57abcffcc23d5ffad9a3f5da12a1d3a0182 else 0)))) else (if j < 718 then (if j < 716 then (if j = 715 then 0x4a2ddf50fb411a6bd59dffd8c1d1cbb016f else 0) else (if j < 717 then (if j = 716 then 0x4a2dafe8bd449bfba19dffd841e5bab2577 else 0) else (if j = 717 then 0x48ec5f4cd34d1c3b8d8dffd9c1adb2aa596 else 0))) else (if j < 719 then (if j = 718 then 0x4d6cbfece7335d3ba9a0ffda11e1c7a8975 else 0) else (if j < 723 then (if j = 719 then 0x4a6b7d55105b197bf1a6ffda9191c9a5d8d else 0) else (if j = 723 then 0x4cab4f48f23d5e7b9986ffdb61a9c1a258f else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 494 then (if j < 316 then (if j < 222 then (if j < 211 then (if j < 207 then (if j < 204 then (if j = 200 then 0x800019b552632a169a6adcda51f2886025a else 0) else (if j = 204 then 0x800019e556556627da87d69ba2227e61a55 else 0)) else (if j < 208 then (if j = 207 then 0x80001ad2045522563645c1abf19e4147e70 else 0) else (if j < 210 then (if j = 208 then 0x80001b55fc5163e5a644c86bb14a4645275 else 0) else (if j = 210 then 0x80001bf6146020155618d1acf0d23443a70 else 0)))) else (if j < 215 then (if j < 212 then (if j = 211 then 0x80001be9d658a2863619cd6be12a424426d else 0) else (if j = 212 then 0x80001c3df15762c5b20ad32bf0f24141a6e else 0)) else (if j < 217 then (if j = 215 then 0x8000180a5b48e72a3185ade8f28e698fd70 else 0) else (if j < 220 then (if j = 217 then 0x800017e2243c698aeda4ace9e2467a90566 else 0) else (if j = 220 then 0x800018269747a7f9a55cb3e8f2526a8cd70 else 0))))) else (if j < 228 then (if j < 224 then (if j < 223 then (if j = 222 then 0x8000176e8e29ad2af965bd2ba106898cd58 else 0) else (if j = 223 then 0x8000183e7126aa0b1585b7ead1967a92150 else 0)) else (if j < 225 then (if j = 224 then 0x8000183a4c3fa50a85baaca8d2ce6691565 else 0) else (if j < 226 then (if j = 225 then 0x800017a64837685abdc1abe7f31e6b91160 else 0) else (if j = 226 then 0x800017d2ba34695a415ebca9b1ba6c8f55d else 0)))) else (if j < 241 then (if j < 238 then (if j = 228 then 0x8000180a6c3b28ea2192b0a9726a778cd65 else 0) else (if j = 238 then 0x800019c31f7215c619c6613109199696537 else 0)) else (if j < 265 then (if j = 241 then 0x800017bab6521ee8a9f976ee4801b79513a else 0) else (if j < 306 then (if j = 265 then 0x8000149f376e6958ad267a313755ba9312e else 0) else (if j = 306 then 0x8000187d9b7ed81752fc46eac8e24f67219 else 0)))))) else (if j < 346 then (if j < 326 then (if j < 321 then (if j < 320 then (if j = 316 then 0x800016ee3d8175463d18422fb8362e8f989 else 0) else (if j = 320 then 0x8000167643836fa4f1d64131d8021c8dd92 else 0)) else (if j < 322 then (if j = 321 then 0x800017121285315419f34230e7f22a8bd9c else 0) else (if j < 324 then (if j = 322 then 0x80001692138e6ca3c64e40f1c80a108c9a5 else 0) else (if j = 324 then 0x8000160a238f28056a4041b1981e018f1a2 else 0)))) else (if j < 337 then (if j < 327 then (if j = 326 then 0x800016fa168ee802f2b13d7227f6128adb9 else 0) else (if j = 327 then 0x80001635fb96a2542aed3d71b839f58ddbe else 0)) else (if j < 342 then (if j = 337 then 0x80001849e783b3b5696247aaf88e6967e0f else 0) else (if j < 344 then (if j = 342 then 0x80325a1aa64095e95611ebac3005dd5f62b else 0) else (if j = 344 then 0x8030faa28f5552593df2e66ca005f35de29 else 0))))) else (if j < 410 then (if j < 378 then (if j < 360 then (if j = 346 then 0x80323a52b44f10792a1dea6c1005f05ee21 else 0) else (if j = 360 then 0x800016a1a391605912268de362469d8125d else 0)) else (if j < 404 then (if j = 378 then 0x800015bd1597a7b8be75961db2a29582e82 else 0) else (if j < 409 then (if j = 404 then 0x803ff7e5c24665efc8c754b7e1cdc0e7565 else 0) else (if j = 409 then 0x803ea8a58f48206ffd1159b6b1e1c9e4961 else 0)))) else (if j < 487 then (if j < 416 then (if j = 410 then 0x803e78e5a648a01ffceb5af6c1c1ccdf175 else 0) else (if j < 417 then (if j = 416 then 0x800016421c9160b387233af3080dfb8d1bd else 0) else (if j = 417 then 0x800015f23299d8f4873d37b28865eb909bb else 0))) else (if j < 488 then (if j = 487 then 0x800015b230e391a76de7635fdbcd936da37 else 0) else (if j < 490 then (if j = 488 then 0x8000160e5cc714e715f569e15ad1a16e236 else 0) else (if j = 490 then 0x8000157219ce94d865ef6861baa99c71635 else 0))))))) else (if j < 605 then (if j < 532 then (if j < 527 then (if j < 496 then (if j < 495 then (if j = 494 then 0x800015f20cbcd74786326a61ba49a270e42 else 0) else (if j = 495 then 0x800014de3aca57c73a1e6ae17ab5966f63c else 0)) else (if j < 499 then (if j = 496 then 0x8000151e2dd292e7923469a17ab9996d244 else 0) else (if j < 510 then (if j = 499 then 0x80001589e2c014d8de3b69e269f1a373244 else 0) else (if j = 510 then 0x803ff689bf728faa9b3912f456d5dd75b10 else 0)))) else (if j < 529 then (if j < 528 then (if j = 527 then 0x800013577b93a408d4f6793ed38a9058158 else 0) else (if j = 528 then 0x80008377789164488d09787ff35e9556955 else 0)) else (if j < 530 then (if j = 529 then 0x8001737b899ae62810d2797ff3729852958 else 0) else (if j < 531 then (if j = 530 then 0x800012a35e9aa5f8193379be73be9356d52 else 0) else (if j = 531 then 0x8000137fed80213970c99f9c1832a96a958 else 0))))) else (if j < 544 then (if j < 537 then (if j < 533 then (if j = 532 then 0x800013fb5785a488d11d9c9c481aa06cd69 else 0) else (if j = 533 then 0x80001323837d6309a92b969d58429e71157 else 0)) else (if j < 539 then (if j = 537 then 0x80001d6d10875f556a2bc793481e6850dfe else 0) else (if j < 541 then (if j = 539 then 0x80001ca0f98c63358e19be94c82671509fe else 0) else (if j = 541 then 0x80001b8ce1856556523fb256880a7152213 else 0)))) else (if j < 599 then (if j < 546 then (if j = 544 then 0x8000145b0f7fa689412990db68de9673965 else 0) else (if j = 546 then 0x800015236c8462e8f0d59e9b88269c6ad76 else 0)) else (if j < 601 then (if j = 599 then 0x8000146f5a95e2187102793f73628d5715f else 0) else (if j < 602 then (if j = 601 then 0x800014ab18952597f11c77fd43c68f59164 else 0) else (if j = 602 then 0x800043c3589be257d1387a3ff3668d55559 else 0)))))) else (if j < 756 then (if j < 742 then (if j < 670 then (if j < 606 then (if j = 605 then 0x800013e72ca0a6e7052f79be93b6945455b else 0) else (if j = 606 then 0x800014bb0ea1e537212879bdb3d28b55966 else 0)) else (if j < 671 then (if j = 670 then 0x803ffc52ac6b23c175f5f242eb11d658e07 else 0) else (if j < 741 then (if j = 671 then 0x803ffb02b34caef2a5c1e0031c41c05a20f else 0) else (if j = 741 then 0x803d87c15aaffc03097400648b176386979 else 0)))) else (if j < 744 then (if j < 743 then (if j = 742 then 0x803ee7f122a17c8349c100655ac78e81569 else 0) else (if j = 743 then 0x803ba8396faf3a64191b00654b234a85988 else 0)) else (if j < 753 then (if j = 744 then 0x803c888943a43af1d9e400638b5f5b88575 else 0) else (if j < 754 then (if j = 753 then 0x803ff6bdbaaffd962c7601271a67857dd7d else 0) else (if j = 754 then 0x803ff4f1f5ac7c8678bc06e70a2f937d56b else 0))))) else (if j < 762 then (if j < 759 then (if j < 758 then (if j = 756 then 0x803ff571da9dbce5a51e0866ba17ab7c15c else 0) else (if j = 758 then 0x803c07ad58a7f9d311bd00645b476087570 else 0)) else (if j < 760 then (if j = 759 then 0x803c3731a5a479e3fd6200638b8f5e86572 else 0) else (if j < 761 then (if j = 760 then 0x803ff5d1e69b3c77d8810fa8496ba275974 else 0) else (if j = 761 then 0x803ff6220fad7d070c2500a77a6f857d17d else 0)))) else (if j < 778 then (if j < 767 then (if j = 762 then 0x803ff51a149f7aa84c7003269abf897b570 else 0) else (if j < 774 then (if j = 767 then 0x803a257d7a8cbff5c5837564a44fc16018b else 0) else (if j = 774 then 0x80001469eab81a5bd98b7deee555e49f96f else 0))) else (if j < 780 then (if j = 778 then 0x803a85d14f85bff4cdf56e66f43bce6017a else 0) else (if j < 782 then (if j = 780 then 0x803985a15290fff4a9d97526a3fbb161d89 else 0) else (if j = 782 then 0x803866093692fff5ad937ca4f3efa45f9a0 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 179 oHint uHint (179+k)) 592 12 := by
  decide +kernel


theorem checked : Rows 179 180 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432)))) (append_segment (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))) (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))))))

end Row179

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
