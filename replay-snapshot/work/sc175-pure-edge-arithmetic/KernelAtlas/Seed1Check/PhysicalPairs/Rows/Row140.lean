import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row140

private def oHint (j : Nat) : Nat := (if j < 442 then (if j < 354 then (if j < 194 then (if j < 191 then (if j < 190 then (if j = 189 then 0xa12ffa2da11e13effe2ddae1179d2caecc7 else 0) else (if j = 190 then 0xa271ba999c2c4ffffe1ee220c74528b9c9e else 0)) else (if j < 192 then (if j = 191 then 0x9c3189956728561ffe42d8a2d7591db7cb1 else 0) else (if j < 193 then (if j = 192 then 0x9df0aa05ac2712cffe1ade2247691db18b8 else 0) else (if j = 193 then 0x9df319d57d30125ffe3ae0e2a74119bc08c else 0)))) else (if j < 351 then (if j < 304 then (if j = 194 then 0x9a724a99ab1f129ffe1ae021773d08bb4b8 else 0) else (if j < 349 then (if j = 304 then 0x29278763544e95fe54a668f533ecfbffd0d else 0) else (if j = 349 then 0x53a026af3e59e1ee340169ab4549d2d951b else 0))) else (if j < 352 then (if j = 351 then 0x3a9d175baa356aeba80c546fa391f5ffcd6 else 0) else (if j < 353 then (if j = 352 then 0x491d664f714da4cdcc01616ca44de6e8117 else 0) else (if j = 353 then 0x389a5767a8332ac9989c522ef2ee11ffcf5 else 0))))) else (if j < 359 then (if j < 356 then (if j < 355 then (if j = 354 then 0x3a5986dbad2e694b94644fad334a0effd0a else 0) else (if j = 355 then 0x3757b6eba236a3a99d2250eca25a1fffd34 else 0)) else (if j < 357 then (if j = 356 then 0x3817678f9d296a08b9064a2c929636ffd29 else 0) else (if j < 358 then (if j = 357 then 0x3413d6fbb42de487cd94482ca19a47ffd5a else 0) else (if j = 358 then 0x369546b7b1272959c4f94a2dd27231ffd26 else 0)))) else (if j < 374 then (if j < 372 then (if j = 359 then 0x3b96479b8e26651861844fab02aa30ffd2b else 0) else (if j < 373 then (if j = 372 then 0x3a56180b992368a70d844aebb25a48ffd2e else 0) else (if j = 373 then 0x3913f767b12b22d71dce4baa91ae53ffd5b else 0))) else (if j < 375 then (if j = 374 then 0x3852b737ba1ee9b7bd6c46acb2025cffd33 else 0) else (if j < 441 then (if j = 375 then 0x36d1e787bb1baab6e5893f2be1ae76ffd56 else 0) else (if j = 441 then 0x3a94e78b8825a1f825d14ce9d25e37ffd53 else 0)))))) else (if j < 744 then (if j < 453 then (if j < 450 then (if j < 449 then (if j = 442 then 0x365216c3b531dae7863d4e2ac13e40ffd79 else 0) else (if j = 449 then 0x3b0d973bf619686691a13a6940deb8ffd83 else 0)) else (if j < 451 then (if j = 450 then 0x39511767ab1ba4375dec4429f1be61ffd6f else 0) else (if j < 452 then (if j = 451 then 0x3b90b70fcf26610729f249a931426fffd76 else 0) else (if j = 452 then 0x3bd367f79f18e85735a6446992266affd55 else 0)))) else (if j < 741 then (if j < 454 then (if j = 453 then 0x3c5167abce1e27365dbd466a918281ffd4c else 0) else (if j < 455 then (if j = 454 then 0x37cca6fff717e7462de13aab20b6a5ffd7f else 0) else (if j = 455 then 0x3e8ad6cbff16e4f6e1e13c2850bebafc99e else 0))) else (if j < 742 then (if j = 741 then 0xf2a3f3ed97fffea3c89a77889f1ba631182 else 0) else (if j < 743 then (if j = 742 then 0xf0e3b4d15bfffc2424ad8007de2bab301a6 else 0) else (if j = 743 then 0xf0e6c429bff57ff4345d70486f5b9c301a0 else 0))))) else (if j < 757 then (if j < 754 then (if j < 752 then (if j = 744 then 0xefe574c573fffbf358cd78c95e8fa83c563 else 0) else (if j < 753 then (if j = 752 then 0xf1a2b3e9b6fffe55442482c56e5b9f2c1d5 else 0) else (if j = 753 then 0xe3635435fbe83cc650017b886deb69339f3 else 0))) else (if j < 755 then (if j = 754 then 0xe12143d209eeba06c8018d45dd4b403d601 else 0) else (if j < 756 then (if j = 755 then 0xf6e3a439aaff3f8570018a422e8b9525207 else 0) else (if j = 756 then 0xe0e134ade2f377b6c80196849c7b4244e03 else 0)))) else (if j < 760 then (if j < 758 then (if j = 757 then 0xf1652371e8fa3ff49c357f458f4b762f9c0 else 0) else (if j < 759 then (if j = 758 then 0xf364a45576fffd5348d583070f0f883218b else 0) else (if j = 759 then 0xf3e6541dbafffe1450518603ced38e305c4 else 0))) else (if j < 761 then (if j = 760 then 0xd161153e08d5b5d7f4018a494beb2144e29 else 0) else (if j < 762 then (if j = 761 then 0xd3a374b629d6b8773c018249bce71a44e0a else 0) else (if j = 762 then 0xcfa174ee2fcdb4787c018f47bc0efd47e3e else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 425 then (if j < 279 then (if j < 222 then (if j < 217 then (if j < 215 then (if j = 172 then 0x803ffad7582829e4d978b3d978f9207ee46 else 0) else (if j < 216 then (if j = 215 then 0x8037578bff659ae5f95d6f3a369959a550e else 0) else (if j = 216 then 0x8037a6dbff5d9d15f986717a86754fad0f3 else 0))) else (if j < 219 then (if j < 218 then (if j = 217 then 0x803756c7ff57dd9641896e3ac6b14ea8101 else 0) else (if j = 218 then 0x803727abff599b15919c6eba867550ac101 else 0)) else (if j < 220 then (if j = 219 then 0x803747e3ff675a754d707139a66d59aa906 else 0) else (if j = 220 then 0x8036b793ff6b9c0535606ef936c95ba2520 else 0)))) else (if j < 228 then (if j < 223 then (if j = 222 then 0x80371627ff58608601906e3996f94da3d13 else 0) else (if j < 224 then (if j = 223 then 0x8037d74fff545b86698c6bfa86c953a3914 else 0) else (if j = 224 then 0x8037f7f3ff57d8a6358f6e7a767557a9109 else 0))) else (if j < 251 then (if j < 241 then (if j = 228 then 0x80368707ff5b1e453da26ef916cd51a7115 else 0) else (if j = 241 then 0x803ff5598ed22182f6fd979f728988bf282 else 0)) else (if j < 277 then (if j = 251 then 0x803ff19f9eca9b25bdb28cd46d415956a87 else 0) else (if j = 277 then 0x80001962a1984af839e18deb792644764aa else 0))))) else (if j < 291 then (if j < 282 then (if j < 280 then (if j = 279 then 0x800019a27e99dc0521a990eb68da35724cd else 0) else (if j < 281 then (if j = 280 then 0x800018e2909fd247c99e8b6b794a44728b9 else 0) else (if j = 281 then 0x800019864a9d9c56e95f8de7494a4c700f3 else 0))) else (if j < 284 then (if j < 283 then (if j = 282 then 0x80001a427492dd83d1e1952b887a2a754cf else 0) else (if j = 283 then 0x80001a5ea08cdb44cdab94ac78b232710bf else 0)) else (if j < 285 then (if j = 284 then 0x80001a0e809724f4095094ab48922f6d8e9 else 0) else (if j = 285 then 0x80001afa8f97a932153f9ceb6836236a4f6 else 0)))) else (if j < 312 then (if j < 310 then (if j < 309 then (if j = 291 then 0x80001a867e8f9f849185976b78a22b700d2 else 0) else (if j = 309 then 0x80001896a39212c84dac89ebe91a4b734bb else 0)) else (if j < 311 then (if j = 310 then 0x800019beb08f1e95f53d90ac78e63c6c8cd else 0) else (if j = 311 then 0x8000198ec992159a0cad866879d2676d4d1 else 0))) else (if j < 420 then (if j < 397 then (if j = 312 then 0x8000198e90991ef605378feae90a3c6c8de else 0) else (if j = 397 then 0x803ffb357c6120068a92c1a687a1ed830b2 else 0)) else (if j < 421 then (if j = 420 then 0x803ff9e56688cd77d3449da2637cdab92bb else 0) else (if j = 421 then 0x80351845db85801baf219060f52557a6a70 else 0)))))) else (if j < 660 then (if j < 589 then (if j < 513 then (if j < 428 then (if j = 425 then 0x800019634e52aa25a50f915e0752744f65e else 0) else (if j < 511 then (if j = 428 then 0x800018cb1b6b6883d58f8d1cd7b6765225a else 0) else (if j = 511 then 0x800013524da1252fec0d5b23e82de9d3d19 else 0))) else (if j < 517 then (if j < 516 then (if j = 513 then 0x800014a62e9a255c58d55f23c841efc8d27 else 0) else (if j = 516 then 0x800013b63c95a84e28725d62f7f9f5d1527 else 0)) else (if j < 518 then (if j = 517 then 0x8000153e079e28ccc0755ce26825facad3b else 0) else (if j = 518 then 0x8000143a31a027de40335ca2e82df3ce92d else 0)))) else (if j < 596 then (if j < 594 then (if j < 592 then (if j = 589 then 0x800013ca1fa9232df8995b641865e5d1910 else 0) else (if j = 592 then 0x800172f608afa22ffc5a5aa17835ecd5935 else 0)) else (if j < 595 then (if j = 594 then 0x800012e6299e679eb07f5be29809f2d651e else 0) else (if j = 595 then 0x800014e9eea366bc74c05ca2c841f4ccd2b else 0))) else (if j < 618 then (if j < 597 then (if j = 596 then 0x800014ea11a226ec3cad5da30865f3c852d else 0) else (if j = 597 then 0x800013ca119e689d1cb35e22082df9ce92c else 0)) else (if j < 659 then (if j = 618 then 0x803ff7a20f9fe4d3ca4d4f221a0eb728ec6 else 0) else (if j = 659 then 0x80001772549c96d6b64463a6c93d67955f4 else 0))))) else (if j < 667 then (if j < 663 then (if j < 661 then (if j = 660 then 0x800017da93859d160e0c6ca7c8f5578da04 else 0) else (if j < 662 then (if j = 661 then 0x8000173a62961b35de4f6866891d5d92604 else 0) else (if j = 662 then 0x8000188254ac51861e3a6226a95157985fb else 0))) else (if j < 665 then (if j < 664 then (if j = 663 then 0x8000174a4cad11365a855d66495d6898dfe else 0) else (if j = 664 then 0x8000185e749717f5e620696729155491e03 else 0)) else (if j < 666 then (if j = 665 then 0x800018ba80a55505f5ee65e789414a975f4 else 0) else (if j = 666 then 0x800018668ca890f5f22d61e7c9395196dfd else 0)))) else (if j < 710 then (if j < 669 then (if j < 668 then (if j = 667 then 0x800018d6b296d7d535f36b27d8f94390a0f else 0) else (if j = 668 then 0x80001796929a1975fa0b66a7692d5393201 else 0)) else (if j < 670 then (if j = 669 then 0x800017425aad1505567e612609555897a0a else 0) else (if j = 670 then 0x8000185a97a6d684463d66e409394d90645 else 0))) else (if j < 765 then (if j < 764 then (if j = 710 then 0x803ff70582e6592542487d589db5c15061c else 0) else (if j = 764 then 0x8003be72200067e5ea46989ec64e5171219 else 0)) else (if j < 769 then (if j = 765 then 0x80077e7e33006895f222941e369e4c7620f else 0) else (if j = 769 then 0x80001c85ae35260606769adfb5e6546a231 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 140 oHint uHint (140+k)) 640 3 := by
  decide +kernel


theorem checked : Rows 140 141 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))))))

end Row140

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
