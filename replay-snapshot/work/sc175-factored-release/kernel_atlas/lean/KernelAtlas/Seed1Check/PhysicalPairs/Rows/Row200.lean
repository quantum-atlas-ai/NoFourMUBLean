import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row200

private def oHint (j : Nat) : Nat := (if j < 767 then (if j < 519 then (if j < 515 then (if j = 514 then 0xc39868f3652d14a636da59e9330a2affd2c else 0) else (if j = 515 then 0xc55a299b5a215c453eb15a69c36e27ffd0d else 0)) else (if j < 598 then (if j = 519 then 0xc21948fb7521596622b258a7d32a35ffd38 else 0) else (if j < 766 then (if j = 598 then 0xc359e92755225706a2c85aa7c3762bffd24 else 0) else (if j = 766 then 0x6c4a7717ff2f0b7a8e32c85eb28cf5643f7 else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0x7688276fff2a4dcb79ced6de9268c76dfd1 else 0) else (if j < 779 then (if j = 778 then 0x6e88c75fff340a4a6228cfdf3294ec5cbf4 else 0) else (if j = 779 then 0x7cc94707ff2f4bcb89f2d51df22ce173bc1 else 0))) else (if j < 781 then (if j = 780 then 0x7d46576bff348a7b29efe15ee23cd1647c7 else 0) else (if j < 782 then (if j = 781 then 0x7489b7abff380c39ae13cadcc25d0869fec else 0) else (if j = 782 then 0x83c7b7bbff374cca75d7dc5c4204ef72bbc else 0)))))

private def uHint (j : Nat) : Nat := (if j < 587 then (if j < 351 then (if j < 213 then (if j < 210 then (if j < 208 then (if j = 207 then 0x803ff406bdbe5b68cd666e1c43ee8472348 else 0) else (if j < 209 then (if j = 208 then 0x803ff496f6a81ea7d969651ca4027779f50 else 0) else (if j = 209 then 0x803ff402c0d3961949446f1d63b6816fb48 else 0))) else (if j < 211 then (if j = 210 then 0x803ff482f6bbda185149669dd3c67676f52 else 0) else (if j < 212 then (if j = 211 then 0x803ff43a99c15a9a0d2e6bdd837e577876a else 0) else (if j = 212 then 0x803ff522f4a71e68a91b621d83d25c7b770 else 0)))) else (if j < 270 then (if j < 214 then (if j = 213 then 0x803ff4bedacf54698d14689f1376647535f else 0) else (if j < 264 then (if j = 214 then 0x803ff5dec5b25809492d665e93ce5e74366 else 0) else (if j = 264 then 0x803b6ffd17709aa3d282472588ad9cb4de6 else 0))) else (if j < 292 then (if j < 275 then (if j = 270 then 0x80359ffd9c725ce65d39d2a09839934e9c3 else 0) else (if j = 275 then 0x803185ca3572001e96dd8e1e6499729fad4 else 0)) else (if j < 337 then (if j = 292 then 0x803ff5e68cc01a59f0df745f43ae3a70b59 else 0) else (if j = 337 then 0x80001549dda162678e475d5cb7d9f4c61bd else 0))))) else (if j < 420 then (if j < 355 then (if j < 353 then (if j = 351 then 0x800f94ca5c91610ffc1a691d77de1daa1c7 else 0) else (if j < 354 then (if j = 353 then 0x800b84664f92a71f6001665de81a21ae5ac else 0) else (if j = 354 then 0x800d44be5890284ebc01671e281622abdb0 else 0))) else (if j < 359 then (if j < 356 then (if j = 355 then 0x800974d63d952bdde001651ee86a21ad995 else 0) else (if j = 356 then 0x8005d51a3d956b1dcc01625e984e29b1197 else 0)) else (if j < 397 then (if j = 359 then 0x8001741a34972e3e0c015ddda85635bc57f else 0) else (if j = 397 then 0x80001476b321ac3a4e5641a714268aa1e65 else 0)))) else (if j < 436 then (if j < 433 then (if j = 420 then 0x80001ace20b41664a1d68662ca6e8b6a4da else 0) else (if j < 435 then (if j = 433 then 0x803a25a154809aa783bb5b51f75a9f41bff else 0) else (if j = 435 then 0x80390614ec8b9c0793c25d53270a8047bff else 0))) else (if j < 439 then (if j < 438 then (if j = 436 then 0x803a15e941a5d695b3d7555336da9e47bff else 0) else (if j = 438 then 0x80392624f4aa97762bd6585416aa834b3ff else 0)) else (if j < 510 then (if j = 439 then 0x803a55b51d9d9866cbc75a13370290457ff else 0) else (if j = 510 then 0x803ff5ed6788a777ee835ddcea1ac421ee2 else 0)))))) else (if j < 731 then (if j < 719 then (if j < 666 then (if j < 660 then (if j = 587 then 0x800b54bdeda6d13ffd337359089e5861a94 else 0) else (if j < 665 then (if j = 660 then 0x800018e27361a698295a74df78c5ef93dc6 else 0) else (if j = 665 then 0x8000193a4f77a358b521789e9945ff8cdb0 else 0))) else (if j < 710 then (if j < 667 then (if j = 666 then 0x8000192e62769fb7f58079e0e911e689db9 else 0) else (if j = 667 then 0x80001946876de31765657a6098eddb8b1cc else 0)) else (if j < 714 then (if j = 710 then 0x803ff89d0c981f09921b735878b64cdb8c9 else 0) else (if j = 714 then 0x80374c2c0192b5554a04555aaa03a068137 else 0)))) else (if j < 725 then (if j < 721 then (if j = 719 then 0x803a47a401ddb0956a3959dceb279a5ccf5 else 0) else (if j < 723 then (if j = 721 then 0x803928d98460fb85fd874ed748a7ff6c96a else 0) else (if j = 723 then 0x80327af801adaee5d229619d39cf326895b else 0))) else (if j < 727 then (if j < 726 then (if j = 725 then 0x8039465daf7b3a969d7651973863ff68983 else 0) else (if j = 726 then 0x8038f5459f7d7ae7698953d82853ff6517d else 0)) else (if j < 730 then (if j = 727 then 0x803977e5e4567a669578509748bbff65d77 else 0) else (if j = 730 then 0x80391a1602367c95a16b4e56c8efff67d70 else 0))))) else (if j < 764 then (if j < 739 then (if j < 734 then (if j = 731 then 0x803929ee301afbd6cd744ed79917ff6156f else 0) else (if j < 736 then (if j = 734 then 0x8038f5960e69f9d7397352d76897ff6118b else 0) else (if j = 736 then 0x8038b862373c3b666d6a5016f8fbff6197f else 0))) else (if j < 762 then (if j < 740 then (if j = 739 then 0x803926a61e5ffa17513d4f5798afff6158f else 0) else (if j = 740 then 0x8039166a6b4db9f74d4d515748dbff5c195 else 0)) else (if j < 763 then (if j = 762 then 0x80001949f599967a814baf173a25d9661cf else 0) else (if j = 763 then 0x803ffb13da00e218492fb0124845a86faad else 0)))) else (if j < 772 then (if j < 765 then (if j = 764 then 0x8034ab97740061081d929cd58861e273e70 else 0) else (if j < 768 then (if j = 765 then 0x80300c0f4b0063c7759896580845e577253 else 0) else (if j = 768 then 0x803ff873543ddf899d3eb5d467b9976f6af else 0))) else (if j < 776 then (if j < 773 then (if j = 772 then 0x803ea9afa20060d9658eb653f825b36b689 else 0) else (if j = 773 then 0x803ff87b5131dbda956cbb93e791af6c2a3 else 0)) else (if j < 777 then (if j = 776 then 0x803ffa3b7817dcb9b567b751d7e5be70e9a else 0) else (if j = 777 then 0x803ffb37b80a6128d10eb61277f99f74e9b else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 200 oHint uHint (200+k)) 576 7 := by
  decide +kernel


theorem checked : Rows 200 201 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row200

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
