import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row345

private def oHint (j : Nat) : Nat := (if j < 554 then (if j < 528 then (if j < 524 then (if j < 522 then (if j < 521 then (if j = 520 then 0x68ee08084399b169fda6aba85979aaacc01 else 0) else (if j = 521 then 0x666d187c019fb07a05c0ab286981b7a8408 else 0)) else (if j < 523 then (if j = 522 then 0x6d2d89a00194ad69f9d7b16969098faa01e else 0) else (if j = 523 then 0x6b2e09381190ef19d1dcb469191596acc01 else 0))) else (if j < 526 then (if j < 525 then (if j = 524 then 0x6bee7948018f6dfa69dbbe69a8d977aa806 else 0) else (if j = 525 then 0x702d1a78018bab99a5f8b52918d581aa431 else 0)) else (if j < 527 then (if j = 526 then 0x70edaad001846979e610bf69887d6ba8434 else 0) else (if j = 527 then 0x6dab69e801942b19c5fbad6828e1a4a3056 else 0)))) else (if j < 538 then (if j < 530 then (if j < 529 then (if j = 528 then 0x6f6cfa9c0186eaa9a610b82908ad85a8435 else 0) else (if j = 529 then 0x6ced19c8018c2b5a39ffbc69389d83a5430 else 0)) else (if j < 537 then (if j = 530 then 0x6cac49dc018bab6a020ab9e888ad8da3c3c else 0) else (if j = 537 then 0xd6259b6a092e08e763fd6cbff2e47ed0dbf else 0))) else (if j < 540 then (if j < 539 then (if j = 538 then 0xdda38bf1fe1b4b977bff743c82c85ce29b9 else 0) else (if j = 539 then 0xdc654bfdad34ca8767ff7abd724c64dcdbe else 0)) else (if j < 541 then (if j = 540 then 0xdce64bd1f72b0aa703ff69ffd25871dadd3 else 0) else (if j < 542 then (if j = 541 then 0xe123fc7998264a5827ff8279d26052ebda9 else 0) else (if j = 542 then 0xe3654be9e31dcd8753ff753bb28049ec1bf else 0)))))) else (if j < 599 then (if j < 558 then (if j < 556 then (if j < 555 then (if j = 554 then 0xd3a77a2a3522cd779ff4677ff37476d01bb else 0) else (if j = 555 then 0xce6919ee2130ce577fdc62bff36898c95ca else 0)) else (if j < 557 then (if j = 556 then 0xe0a4db720111cde7f7ff767a732448ed9a0 else 0) else (if j = 557 then 0xdfe68bd9fd19cb37c7ff687dc28867e61ca else 0))) else (if j < 560 then (if j < 559 then (if j = 558 then 0xe0286b55ec230d477fff68be627c61e5dc8 else 0) else (if j = 559 then 0xe4275baddc148da82fff6ffad2a44ef3db5 else 0)) else (if j < 561 then (if j = 560 then 0xd62999be31188f980fff65ff239865da1ad else 0) else (if j = 561 then 0xd9a7baf5d52b0b682bff73bdb2ec67ddda6 else 0)))) else (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x726b7b4001892729921eb22858898aa3c6f else 0) else (if j = 600 then 0x70ac4ab80187e87a160dbc28b87577a3859 else 0)) else (if j < 602 then (if j = 601 then 0x706bcaf00184e789e228b9e8886984a1c63 else 0) else (if j = 602 then 0x70ec6ba8018067798624bb28a8897aa5851 else 0))) else (if j < 607 then (if j < 604 then (if j = 603 then 0x6f2b1b14018467c9b629b627f88d92a0c6a else 0) else (if j = 604 then 0x71ab7c44017fe339aa3cb968185d80a1079 else 0)) else (if j < 672 then (if j = 607 then 0x6eababbc017ae519f640c02818557f9e86a else 0) else (if j < 676 then (if j = 672 then 0x8bf1e6b6b057ca68636effd318f4b15928c else 0) else (if j = 676 then 0x8af2656ead6b8819076bffd13900bb586a2 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 721 then (if j < 638 then (if j < 584 then (if j < 471 then (if j < 470 then (if j = 466 then 0x803ff9612c6af2b376bf7178f900bb819a1 else 0) else (if j = 470 then 0x803ff89942666d7526da6c78f928d27dda5 else 0)) else (if j < 475 then (if j = 471 then 0x803ff8817972abc456c577f858ecc27d5a4 else 0) else (if j < 536 then (if j = 475 then 0x803ff7dd5d6d6b94df027bf918bcb6761be else 0) else (if j = 536 then 0x800016d656911dd9f957615e76aaadbcd43 else 0)))) else (if j < 592 then (if j < 587 then (if j = 584 then 0x803cc45e18e6e4bba8045893cffe8a62d4d else 0) else (if j = 587 then 0x8031c4de32c6228d58016657fcfa5c6a5a3 else 0)) else (if j < 593 then (if j = 592 then 0x803f460dbce4e8d61d1c57d27ffe996295b else 0) else (if j < 636 then (if j = 593 then 0x803595d61cc76cba1c015e957d8e8167dad else 0) else (if j = 636 then 0x8037273fab65a6259134483ff9519b71527 else 0))))) else (if j < 670 then (if j < 645 then (if j < 639 then (if j = 638 then 0x80373763aa6128c5e4fe49fff9199771532 else 0) else (if j = 639 then 0x8036d68fb459ea76111f4bfff945906dd34 else 0)) else (if j < 651 then (if j = 645 then 0x803737eba96463e56542453ff955a672523 else 0) else (if j < 654 then (if j = 651 then 0x8039575160e95935ca22589afffe1960d57 else 0) else (if j = 654 then 0x803956918beb986749cb5f594ffe1a60556 else 0)))) else (if j < 706 then (if j < 671 then (if j = 670 then 0x800016922c9c6155126744f26a69c28d135 else 0) else (if j = 671 then 0x800015323b876ab63e2444f2ba89c98d91c else 0)) else (if j < 707 then (if j = 706 then 0x800b9e6401abe4148a53ad1a585dff6b9dc else 0) else (if j < 717 then (if j = 707 then 0x8037e7179f6f2355a94b46fff971a97091a else 0) else (if j = 717 then 0x80001de4b193ea34ddbf4ab0090e3783d42 else 0)))))) else (if j < 732 then (if j < 727 then (if j < 724 then (if j < 723 then (if j = 721 then 0x8000165edf80e527596446b1893e2f84d38 else 0) else (if j = 723 then 0x80057ffccb6aeae47dd054af1902238054e else 0)) else (if j < 725 then (if j = 724 then 0x80001526ab982337859c4d30194a2884d3c else 0) else (if j < 726 then (if j = 725 then 0x800015670b87a517396347f2f9422a8292a else 0) else (if j = 726 then 0x800014fab98ee38815954deff912288753e else 0)))) else (if j < 729 then (if j < 728 then (if j = 727 then 0x8000162f6166a627414f4674392e2782d20 else 0) else (if j = 728 then 0x800015e7147fa347a55d4772c9362184d32 else 0)) else (if j < 730 then (if j = 729 then 0x80001593067a62b805864bf1c90a1f86936 else 0) else (if j < 731 then (if j = 730 then 0x80001717d047a7f6dd1e42b659621d8150e else 0) else (if j = 731 then 0x800017f7db27e777793d4775591e1883119 else 0))))) else (if j < 737 then (if j < 734 then (if j < 733 then (if j = 732 then 0x800014e32c85a27755914af3d9461a82521 else 0) else (if j = 733 then 0x8000156b7668238779814974f9321782519 else 0)) else (if j < 735 then (if j = 734 then 0x8000154f6a732437456a497579261981518 else 0) else (if j < 736 then (if j = 735 then 0x800015879b70a247455446b719460a80912 else 0) else (if j = 736 then 0x800036afff426666f13344f8194e0e7f504 else 0)))) else (if j < 740 then (if j < 738 then (if j = 737 then 0x800015333085e1a7c5684a73f9261183d2a else 0) else (if j < 739 then (if j = 738 then 0x800015535a6e6277f57e4cf498ee0f84524 else 0) else (if j = 739 then 0x800016577b69a537652445f5991a1882521 else 0))) else (if j < 746 then (if j = 740 then 0x800016abe94ee5a6b13547f9291a067d903 else 0) else (if j < 747 then (if j = 746 then 0x800d5ffc019124c45e57b01be861eb6bdc9 else 0) else (if j = 747 then 0x800d4f64019563e4c261aa5b8849f66d9da else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 345 oHint uHint (345+k)) 432 6 := by
  decide +kernel


theorem checked : Rows 345 346 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment pass336 (append_segment pass352 pass368)) (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)))))

end Row345

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
