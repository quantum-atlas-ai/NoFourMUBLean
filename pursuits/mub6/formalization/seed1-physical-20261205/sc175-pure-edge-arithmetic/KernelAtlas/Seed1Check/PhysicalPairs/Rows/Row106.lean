import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row106

private def oHint (j : Nat) : Nat := (if j < 406 then (if j < 237 then (if j < 232 then (if j = 231 then 0x331fe49e02923ff479712bd86adae353add else 0) else (if j < 235 then (if j = 232 then 0x2fa0046a318dbff42d7526964b22ee56aea else 0) else (if j = 235 then 0x315ff41e11907ff4698d3114eb56dd58ed2 else 0))) else (if j < 404 then (if j < 403 then (if j = 237 then 0x369d4449d8983ff4bd873514cbf2db58aa2 else 0) else (if j = 403 then 0x10dfa3cb6ff388bcf0010caede0113d64ff else 0)) else (if j < 405 then (if j = 404 then 0x105b24df2ff048ed0801182b3d451dd4d37 else 0) else (if j = 405 then 0x6da646742fac01e2c2a066b6ea51adc106 else 0)))) else (if j < 411 then (if j < 409 then (if j < 407 then (if j = 406 then 0x9d8658b2af182adf8010ceabe1924d4d2d else 0) else (if j = 407 then 0x179e14cb4fe589bd18010eee7de924cc518 else 0)) else (if j < 410 then (if j = 409 then 0x12ddc4a377f844acb401112ccdf91fd7cfd else 0) else (if j = 410 then 0xed7e5873bf903fcec011c290d8515d8931 else 0))) else (if j < 413 then (if j < 412 then (if j = 411 then 0x13dc855f63f5401d441c0dac0e9528d38f6 else 0) else (if j = 412 then 0x17de648f63f7c01cf45a0fac2ea12ad30e9 else 0)) else (if j < 414 then (if j = 413 then 0x19ddb54342ec401da0540b2c9f052ccb4f5 else 0) else (if j = 414 then 0xe1be3ff77fa442d6c0105ae4ed104d94f1 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 473 then (if j < 340 then (if j < 299 then (if j < 270 then (if j < 149 then (if j < 145 then (if j = 141 then 0x803ff34f50afa255ad889df7f34dea6c59f else 0) else (if j < 146 then (if j = 145 then 0x803ff5d72eadde72f6038178f2f219731ca else 0) else (if j = 146 then 0x803ff47f32ace074a1c893f7431201711b5 else 0))) else (if j < 172 then (if j = 149 then 0x803ff58f1eab6093b1db89f7731605745c6 else 0) else (if j < 198 then (if j = 172 then 0x803ffec5b1805f11724d0425389b0483268 else 0) else (if j = 198 then 0x803896fbb383d59884f95b7ff51205671b7 else 0)))) else (if j < 295 then (if j < 281 then (if j = 270 then 0x8000151dc39467c8f1ee53d5ea3aac81217 else 0) else (if j < 293 then (if j = 281 then 0x803e44361792801e8af03c2f741b3eabd28 else 0) else (if j = 293 then 0x803f35397d96deeffcee441a45663bd765f else 0))) else (if j < 297 then (if j = 295 then 0x803e45056496de1ffd224d18b58e31de238 else 0) else (if j < 298 then (if j = 297 then 0x803d150d8a94db4ffd2d5397755e42db239 else 0) else (if j = 298 then 0x803d74fd8c95dcbffd14515955423bd424d else 0))))) else (if j < 333 then (if j < 304 then (if j < 300 then (if j = 299 then 0x803a8551ba8f999ffd1c4999e57652ce656 else 0) else (if j < 301 then (if j = 300 then 0x803ad53dc1911a5ffd09465b950e5ec866d else 0) else (if j = 301 then 0x803dc44594911f1ffd284b9905b631d7249 else 0))) else (if j < 305 then (if j = 304 then 0x803a651db68ad90ffd4a4e97b5ae4ed7238 else 0) else (if j < 332 then (if j = 305 then 0x803b1461c78c1c5ffd2e4b9a758244cba5a else 0) else (if j = 332 then 0x803af579ad8ed92ffd294a9955924ad4244 else 0)))) else (if j < 336 then (if j < 334 then (if j = 333 then 0x803ac541b691998ffd1e4c5b55324ecae56 else 0) else (if j < 335 then (if j = 334 then 0x803ba495b68c5b9ffd3e4c59d58a43d2247 else 0) else (if j = 335 then 0x8038357de38d16bffd2144dbb56a60c6261 else 0))) else (if j < 338 then (if j < 337 then (if j = 336 then 0x80361559de8dd3effd594f1cb50e68bfa51 else 0) else (if j = 337 then 0x803a4539c48c981ffd3d5219e5fe26cda40 else 0)) else (if j < 339 then (if j = 338 then 0x800019d6275f2695ae1d6f21735af37d274 else 0) else (if j = 339 then 0x80001a6a3f58e6a50a22702102f3077ba83 else 0)))))) else (if j < 444 then (if j < 346 then (if j < 343 then (if j < 341 then (if j = 340 then 0x80001a5e325a26652e286ba1f30b087ca7d else 0) else (if j < 342 then (if j = 341 then 0x800019b22958a6d5d2326f61434efa7be77 else 0) else (if j = 342 then 0x800019de2c51e645de456a618347077d279 else 0))) else (if j < 344 then (if j = 343 then 0x800019ca29566605ea3c6a22434af37d67f else 0) else (if j < 345 then (if j = 344 then 0x800019f22859a555f62d6d60c35ef97f276 else 0) else (if j = 345 then 0x8000196e1d5d65b6422f68e23392eb7fa70 else 0)))) else (if j < 386 then (if j < 384 then (if j = 346 then 0x80001a0e2f50a4d60e456aa15352f27ee85 else 0) else (if j < 385 then (if j = 384 then 0x803ff7c87d8b666ca1e1516f75b2ea3ca81 else 0) else (if j = 385 then 0x803ff8509f90a2cc79cc4feeb612e83da78 else 0))) else (if j < 388 then (if j < 387 then (if j = 386 then 0x803ff7d4be83e5aca1c6562ea5d2ec3b675 else 0) else (if j = 387 then 0x803ff85cd391a34c758850ad864eef3ce72 else 0)) else (if j < 443 then (if j = 388 then 0x803ff8387884671ce9c7572fa5d6ee39e64 else 0) else (if j = 443 then 0x80001a026d9ba864610195a4085eff4e11e else 0))))) else (if j < 457 then (if j < 447 then (if j < 445 then (if j = 444 then 0x80001a22649f6824a0e895e49842fd4e51a else 0) else (if j < 446 then (if j = 445 then 0x80001a1a669a675479129523d852f65191f else 0) else (if j = 446 then 0x800019b64e98e6d5292692a3382eeb54d3a else 0))) else (if j < 448 then (if j = 447 then 0x80001a026c99a794d4fa93e45842f84e92b else 0) else (if j < 456 then (if j = 448 then 0x80001996519ae6d5551892e3a82ae55493b else 0) else (if j = 456 then 0x800019d65d95e5f531269263a83ee154d3b else 0)))) else (if j < 468 then (if j < 466 then (if j = 457 then 0x800019d66099e774a91d9423885aef53d25 else 0) else (if j < 467 then (if j = 466 then 0x803ff824b689a5ebc9d651f00596eb3fe6d else 0) else (if j = 467 then 0x803ff8887281e78c49e457716586ed3c253 else 0))) else (if j < 470 then (if j < 469 then (if j = 468 then 0x803ff8a0838c274c1db3517095b2f73d65c else 0) else (if j = 469 then 0x803ff8f0b68b248bf9a6532fb5def93e252 else 0)) else (if j < 472 then (if j = 470 then 0x803ff868c77b269c05d259f0156af83d254 else 0) else (if j = 472 then 0x803ff9089784666c8198572f95cf073aa49 else 0))))))) else (if j < 624 then (if j < 534 then (if j < 505 then (if j < 476 then (if j < 474 then (if j = 473 then 0x803ff808987d699c31d45830d552f63c25b else 0) else (if j < 475 then (if j = 474 then 0x803ff8fcd287a71bf16b53aee5a7173da4f else 0) else (if j = 475 then 0x803ff868d27929fba9ae58f044f31b3de4d else 0))) else (if j < 503 then (if j = 476 then 0x803ff8ec9f7ee97b6dc057f2254afe3d63b else 0) else (if j < 504 then (if j = 503 then 0x800019ae53956724f5399222d842ec54d3c else 0) else (if j = 504 then 0x800019aa58936635513490e31832e455548 else 0)))) else (if j < 519 then (if j < 506 then (if j = 505 then 0x8000198653972765013491e2f84ee85593a else 0) else (if j < 514 then (if j = 506 then 0x800019c2679767d46d2f94233882ea53926 else 0) else (if j = 514 then 0x8038be2dc96ac5549b83ffde14e60079d0b else 0))) else (if j < 532 then (if j < 531 then (if j = 519 then 0x8038fde5e45f8cf41351ffdc45d5e475917 else 0) else (if j = 531 then 0x80001515c09fd9ba02634ce226ce61a2211 else 0)) else (if j < 533 then (if j = 532 then 0x800016257b9cda494a9656e0f5e28ba260d else 0) else (if j = 533 then 0x800014d992a6595a32804ce1565e78a6613 else 0))))) else (if j < 578 then (if j < 575 then (if j < 544 then (if j = 534 then 0x80001681a1981699769c52a1058292a4a26 else 0) else (if j < 546 then (if j = 544 then 0x800015c957a3daf9d6855a22a762249f9f4 else 0) else (if j = 546 then 0x800016e96f9b58c9528b562115c28ea2e13 else 0))) else (if j < 576 then (if j = 575 then 0x803ffcb1887e35d59499e6dfb4c99f7cd9f else 0) else (if j < 577 then (if j = 576 then 0x803ffbc9c87d74a7f012dc5c2495c087dc0 else 0) else (if j = 577 then 0x803ffcb5996eb516ac8bec1df4f9a17e192 else 0)))) else (if j < 619 then (if j < 581 then (if j = 578 then 0x803ffd658a7636548cc3f51f34f19078586 else 0) else (if j < 582 then (if j = 581 then 0x803fec35c87a34980401e3db14adc2859b4 else 0) else (if j = 582 then 0x803ffd917f6eb6151cc2fc1e15258e76d77 else 0))) else (if j < 622 then (if j < 621 then (if j = 619 then 0x8039c6959b493ff67a03626003a7f07a1bb else 0) else (if j = 621 then 0x8038475182547ff5f9e15d61d383d97adce else 0)) else (if j < 623 then (if j = 622 then 0x803947058649bff6420c5ea2633fe178dd1 else 0) else (if j = 623 then 0x803a26698449fff67e2262a0f3b3e3799b7 else 0)))))) else (if j < 663 then (if j < 646 then (if j < 629 then (if j < 625 then (if j = 624 then 0x8038e68dad423ff66a176161434beb77dd2 else 0) else (if j < 628 then (if j = 625 then 0x803956598c497ff61e3c6062835bdd789c8 else 0) else (if j = 628 then 0x8038b7195b4c7ff69e0d622283dfbb785c2 else 0))) else (if j < 630 then (if j = 629 then 0x8038f6e197433ff64e1c5e62b2ebea77ddf else 0) else (if j < 631 then (if j = 630 then 0x803a361d915b3ff5323661a2247fa9781b3 else 0) else (if j = 631 then 0x803a16dd894d3ff651fc63a1f4b39a75db9 else 0)))) else (if j < 659 then (if j < 647 then (if j = 646 then 0x803ffd15917a7855c853ee5e64cda07b997 else 0) else (if j < 650 then (if j = 647 then 0x803ffbb9da70b418ec03df1ae4a1c489db7 else 0) else (if j = 650 then 0x803ffd35a46df766744bf51c64cda97d58d else 0))) else (if j < 661 then (if j < 660 then (if j = 659 then 0x800018160353201b8dc985a7741a5d93dbc else 0) else (if j = 660 then 0x8000187e1e4b623ba58b8767f4267394195 else 0)) else (if j < 662 then (if j = 661 then 0x80001801fa5720ab2dd68127645a6990dc1 else 0) else (if j = 662 then 0x8000180df054214b99c48726f41a5b911cc else 0))))) else (if j < 669 then (if j < 666 then (if j < 664 then (if j = 663 then 0x80001775fa569eab4e147da8241251925e6 else 0) else (if j < 665 then (if j = 664 then 0x8000184e015021dba1a787a7543666911b1 else 0) else (if j = 665 then 0x80001862025323abc1718f6664126691da9 else 0))) else (if j < 667 then (if j = 666 then 0x800017ee0b50e0abb9c186a7e3f65d929c0 else 0) else (if j < 668 then (if j = 667 then 0x8000185a164ca35bbd7f8be8044e5d9099d else 0) else (if j = 668 then 0x800018461753221b8d8a8b27b4565792d9f else 0)))) else (if j < 754 then (if j < 676 then (if j = 669 then 0x80001781ef5c5fcafa097de7a462558f1e3 else 0) else (if j < 751 then (if j = 676 then 0x8000174e6f9893f9c9a48c54592a07981e0 else 0) else (if j = 751 then 0x800d8ffc9464e25741e14be6b52a9398224 else 0))) else (if j < 760 then (if j < 756 then (if j = 754 then 0x803ff6422a375e6da61d9e536a0a8f4123e else 0) else (if j = 756 then 0x803ff6065829dfbdda119d131a7a9a41a20 else 0)) else (if j < 765 then (if j = 760 then 0x803ff6723f28a0ee31eca2141a6a863da23 else 0) else (if j = 765 then 0x8000ccb2d4006859053a76ec3242cca5974 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 106 oHint uHint (106+k)) 672 5 := by
  decide +kernel


theorem checked : Rows 106 107 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row106

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
