import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row124

private def oHint (j : Nat) : Nat := (if j < 440 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x53ec0835cfd52b7568cc325ac9e3ff4c5d6 else 0) else (if j < 405 then (if j = 404 then 0x55ad482de2db6b9510b72c9c49a3ff4cde3 else 0) else (if j = 405 then 0x4fec4871c6d96995a8c62d1aca17ff48dea else 0))) else (if j < 407 then (if j = 406 then 0x516d7885cedfeb24f4b4245cfa03ff489f1 else 0) else (if j < 408 then (if j = 407 then 0x51ac6885bad9abf520c62a9c0a3fff485d8 else 0) else (if j = 408 then 0x4e6b38c1a4d76a1584dd2e1a4a7fff485d7 else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x536be839c3de68f568dd2edcc9c7ff475df else 0) else (if j < 411 then (if j = 410 then 0x54ed6825dae4a9750cc2275e9983ff471f0 else 0) else (if j = 411 then 0x4eabc89da9e3280568dd285cea2bff43de9 else 0))) else (if j < 414 then (if j < 413 then (if j = 412 then 0x4d2a889da3dde67600ea305ada3fff44de3 else 0) else (if j = 413 then 0x492ac91983e1e705c8e3279aeacbff42de6 else 0)) else (if j < 415 then (if j = 414 then 0x4eeb1869a5dca8d5e0dc2f1bda3bff43ddc else 0) else (if j = 415 then 0x526d1831c6e0ebc520b9269eb9f7ff421e7 else 0))))) else (if j < 665 then (if j < 661 then (if j < 659 then (if j = 440 then 0x2b231a68673277b45bab8f0d92f7f70b3ff else 0) else (if j < 660 then (if j = 659 then 0x51d3178b84734e956e822b681735f240fff else 0) else (if j = 660 then 0x5852182781658fe5827c2a2a96e9e93efff else 0))) else (if j < 663 then (if j < 662 then (if j = 661 then 0x5b51e7e75f720eb502af2de92699e2483ff else 0) else (if j = 662 then 0x4a93a797a3784d849a9121a6c7d5ff427ff else 0)) else (if j < 664 then (if j = 663 then 0x5053277b847a4cb4d6b02a66f751e946fff else 0) else (if j = 664 then 0x515317e38f6f8f04de8e25e8976df140fff else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x4dd227d3a8720e052e691ea88796123d3ff else 0) else (if j < 667 then (if j = 666 then 0x4cd237e3a5724c75028d1ee8e7ba023d7ff else 0) else (if j = 667 then 0x5091e837a568cec4d6841daa479dfe3bbff else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0x571107e7866d0ec59276266a56f1fc3e3ff else 0) else (if j = 669 then 0x5791c7bb6a7a4d3462ce29e7b6e5e54bfff else 0)) else (if j < 671 then (if j = 670 then 0x4d52279f6b89cf927aeb1b27d801fe423ff else 0) else (if j = 671 then 0x609097534272135426df2aeb4635ef45bff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 272 then (if j < 152 then (if j < 139 then (if j < 134 then (if j < 130 then (if j < 129 then (if j = 128 then 0x8000180a887a5baa7936792436b663785e9 else 0) else (if j = 129 then 0x800017b27a8edd49a12679a436d25f7b9d6 else 0)) else (if j < 133 then (if j = 130 then 0x800017825d82dc89619a79e546f25e745db else 0) else (if j = 133 then 0x800017c23d8997a79a4c87a73929836b1f8 else 0))) else (if j < 136 then (if j < 135 then (if j = 134 then 0x800018c26997973659fd88a778d9a36b9e8 else 0) else (if j = 135 then 0x8000177a919051a82a2a852839797d689f1 else 0)) else (if j < 137 then (if j = 136 then 0x8000163e637ed579b25285a819a95d6b1f8 else 0) else (if j < 138 then (if j = 137 then 0x800016ee2f9998d822188666d98d746e9ef else 0) else (if j = 138 then 0x8000176e90a2d58719e883e7b961886ede5 else 0))))) else (if j < 146 then (if j < 144 then (if j < 140 then (if j = 139 then 0x800013e29240a5faaa6b3daa93c2b6aae10 else 0) else (if j = 140 then 0x800014b6ba4ea52a020b3eaa842e9fa6a19 else 0)) else (if j < 145 then (if j = 144 then 0x8000158a7a4521b9ba8b42a9b4429baa207 else 0) else (if j = 145 then 0x8000162e533d63a8a6d044a9844a9bab1fb else 0))) else (if j < 148 then (if j < 147 then (if j = 146 then 0x8000150a865b2359265145a9544e8da6a19 else 0) else (if j = 147 then 0x800014f63f5025c9968645692426a1a8e0a else 0)) else (if j < 149 then (if j = 148 then 0x800014668a4ca838fa6c40ea23eaa7a8a16 else 0) else (if j < 150 then (if j = 149 then 0x8000165a6857e2d89a5348a8d4be84a3e0c else 0) else (if j = 150 then 0x8000163a325962d84ea04fa7f4927ca2217 else 0)))))) else (if j < 162 then (if j < 156 then (if j < 154 then (if j < 153 then (if j = 152 then 0x8000186262881c5909617ea4d6fe57745d2 else 0) else (if j = 153 then 0x8000181e78971967c9a07da6a75a396d5dc else 0)) else (if j < 155 then (if j = 154 then 0x8000190e728c176729de82a787722965de2 else 0) else (if j = 155 then 0x8000188e40979c6745ad8266075a436f5be else 0))) else (if j < 158 then (if j < 157 then (if j = 156 then 0x800019b6308956d55a7e8728e7d21b5d5d3 else 0) else (if j = 157 then 0x8000192a417f1956ae3a8367d7762e64dda else 0)) else (if j < 160 then (if j = 158 then 0x8000181a2e8e1d07e1ce7f25d73a52705c5 else 0) else (if j < 161 then (if j = 160 then 0x8000184a8785991849b07d270722376c5ed else 0) else (if j = 161 then 0x800018d24b889d3785ae83a6172243709c4 else 0))))) else (if j < 192 then (if j < 189 then (if j < 164 then (if j = 162 then 0x800018a2518f9986621d81a837862a659d5 else 0) else (if j = 164 then 0x8000194a39929b560df7896707822a671c3 else 0)) else (if j < 190 then (if j = 189 then 0x800017be6c801558de198867f94d7f69dea else 0) else (if j < 191 then (if j = 190 then 0x80001796a396123885db85e8398d826adde else 0) else (if j = 191 then 0x8000162a379019797e08866739c15e6fdea else 0)))) else (if j < 194 then (if j < 193 then (if j = 192 then 0x800017c67f8e17a7620486a839018a6d5ea else 0) else (if j = 193 then 0x800015f286989588ea0985e7f9c55d6c9f0 else 0)) else (if j < 231 then (if j = 194 then 0x80001746938ad698e1cf87e86959776cde1 else 0) else (if j < 232 then (if j = 231 then 0x80001b72b93a61f96d0c761ea47e75c658b else 0) else (if j = 232 then 0x80001c267153e288b0e87c9e949a8ec016a else 0))))))) else (if j < 591 then (if j < 517 then (if j < 511 then (if j < 397 then (if j < 276 then (if j = 272 then 0x80001879669e47bbfe8c9e5a49b50f85657 else 0) else (if j = 276 then 0x80001839779e069cea649d5a39a1108665a else 0)) else (if j < 510 then (if j = 397 then 0x803ff5a53799aaba11cb2acadcd660a3a77 else 0) else (if j = 510 then 0x803ffb80d6ab8eeab606a39ee5a2e34d602 else 0))) else (if j < 513 then (if j < 512 then (if j = 511 then 0x80001896695e21dc68c39fa6767e70864f6 else 0) else (if j = 512 then 0x800018227f5961adec809fe7367689820e2 else 0)) else (if j < 515 then (if j = 513 then 0x8000193e535adfda85559ea5669e598c503 else 0) else (if j < 516 then (if j = 515 then 0x80001a06525562f84997a12546aa3e8e50a else 0) else (if j = 516 then 0x800018fe674ea55b3500a166468673890e2 else 0))))) else (if j < 558 then (if j < 555 then (if j < 540 then (if j = 517 then 0x800019a24759258a210da325866a628acf8 else 0) else (if j = 540 then 0x8000168efba0182795774cda995dc68fabe else 0)) else (if j < 557 then (if j = 555 then 0x800016974d9b94e8453b495a395dc4902d2 else 0) else (if j = 557 then 0x800015ef0292d5b8a1ae5159e915bc926c9 else 0))) else (if j < 586 then (if j < 560 then (if j = 558 then 0x800015c30ca29a27b1654a1b3971c08eec6 else 0) else (if j = 560 then 0x8000163b128b583905694f5aa919bd906cd else 0)) else (if j < 587 then (if j = 586 then 0x800017a278641ddfd040a066564e9c840de else 0) else (if j < 588 then (if j = 587 then 0x800d66da3a7f52cffce590e3b716687e160 else 0) else (if j = 588 then 0x8003e76276641b2ffc719c66268699804f5 else 0)))))) else (if j < 616 then (if j < 611 then (if j < 609 then (if j < 608 then (if j = 591 then 0x8000188a625f631d6875a1e6464e8b850e7 else 0) else (if j = 608 then 0x80001626299724c8bd7585a63a06176cd3e else 0)) else (if j < 610 then (if j = 609 then 0x800017b5ee8ca5788d77896509e2146995a else 0) else (if j = 610 then 0x800016966a9e9ff7599d84251a060a70557 else 0))) else (if j < 613 then (if j < 612 then (if j = 611 then 0x8000171e4591a0e82993876589e20b6d956 else 0) else (if j = 612 then 0x800015da34a1e089ad5785a73a1e056d936 else 0)) else (if j < 614 then (if j = 613 then 0x8000169278b65bb7fd4b8265ca3dfd6f157 else 0) else (if j < 615 then (if j = 614 then 0x800017c672a7da77a16885e52a01fb6d56d else 0) else (if j = 615 then 0x8000186a7da09e95ed7c8623c9ee086c17f else 0))))) else (if j < 703 then (if j < 658 then (if j < 617 then (if j = 616 then 0x800017822f9fa3f825278625ea0e1467558 else 0) else (if j = 617 then 0x8000182a1a8ea646b58e8c6369e21366579 else 0)) else (if j < 674 then (if j = 658 then 0x800017116c4629cc42078360b563567d543 else 0) else (if j < 676 then (if j = 674 then 0x800018f55aa0e2c6d6115c94f93a41a3a1a else 0) else (if j = 676 then 0x800018a545926188123b595588ee36a862a else 0)))) else (if j < 706 then (if j < 705 then (if j = 703 then 0x8037e4fa4e6d97fdd9ca79d555b5fdffd5c else 0) else (if j = 705 then 0x80386855f14ed8bd0df17f15a5cdebffd50 else 0)) else (if j < 745 then (if j = 706 then 0x80383d20e34c5cfb65fb841695add1ffd4c else 0) else (if j < 747 then (if j = 745 then 0x803768a5577118ece5f57c9615a5efffd55 else 0) else (if j = 747 then 0x8037eee0015a9bab4e4e831725c1d5fd946 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 124 oHint uHint (124+k)) 656 3 := by
  decide +kernel


theorem checked : Rows 124 125 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row124

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
