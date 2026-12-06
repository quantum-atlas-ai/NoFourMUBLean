import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row288

private def oHint (j : Nat) : Nat := (if j < 724 then (if j < 503 then (if j < 447 then (if j < 445 then (if j < 444 then (if j = 443 then 0x64d44a762e9bc74af9a0a5e41006019aeb7 else 0) else (if j = 444 then 0x66945ae237a1853ae988a6a40006019ceae else 0)) else (if j < 446 then (if j = 445 then 0x68543b02349ec3eab5b1a6e390060a9c2ac else 0) else (if j = 446 then 0x69937ba1f59b457b5994a5e31005fca26ad else 0))) else (if j < 456 then (if j < 448 then (if j = 447 then 0x6953aaf22aa185dae589a6239006079eea8 else 0) else (if j = 448 then 0x6d132bbe0fa044db017ca622d00602a46a4 else 0)) else (if j < 457 then (if j = 456 then 0x6e533bd618a1825ad99ba662b0060da2e9f else 0) else (if j = 457 then 0x6e135b5a2ea0848a8599a82290060ea1a9f else 0)))) else (if j < 618 then (if j < 505 then (if j < 504 then (if j = 503 then 0x69930b65d79447dba9a5a6a2a005fca26b2 else 0) else (if j = 504 then 0x6d52abc1e39a063b6d95a5e2600602a56a6 else 0)) else (if j < 506 then (if j = 505 then 0x6e12bb89f29a078b318ba762300601a56a5 else 0) else (if j = 506 then 0x6dd30b161b9bc6daada4a96230060fa0ea2 else 0))) else (if j < 721 then (if j < 720 then (if j = 618 then 0xd15ca49297397d8cc0592feeb007ddce13a else 0) else (if j = 720 then 0x8b779871d47d7ba5e8d4ffe655fad142c46 else 0)) else (if j < 722 then (if j = 721 then 0x8b36b9319a87790608daffe3f56ae046073 else 0) else (if j = 722 then 0x8d7528f59381b9161502ffe3c55ae649069 else 0))))) else (if j < 732 then (if j < 728 then (if j < 726 then (if j < 725 then (if j = 724 then 0x85f9e7e22570bed5e8a4ffea4622c43cc24 else 0) else (if j = 725 then 0x847a876646767da64c88ffe9a59aed39037 else 0)) else (if j < 727 then (if j = 726 then 0x81b9e6fa696c3dc69c91ffeaa602e133030 else 0) else (if j = 727 then 0x867897e229733b268cacffe6952b083c05a else 0))) else (if j < 730 then (if j < 729 then (if j = 728 then 0x8376787df67bb966a4acffe6054ad141c7c else 0) else (if j = 729 then 0x837687ae25723a26f8b5ffe6f56ae23c869 else 0)) else (if j < 731 then (if j = 730 then 0x8835da05c76e390618dbffe37493024708c else 0) else (if j = 731 then 0x8475a94a4151791714c2ffe4348b123ec93 else 0)))) else (if j < 737 then (if j < 734 then (if j < 733 then (if j = 732 then 0x863707920b753c8678c2ffe8355add42048 else 0) else (if j = 733 then 0x88f577c9ee76f9f6bce4ffe584f2f645467 else 0)) else (if j < 735 then (if j = 734 then 0x8178669a756c3ca7248fffe974ff0038c4e else 0) else (if j = 735 then 0x803587922f74b9e7489affe744a2e042881 else 0))) else (if j < 739 then (if j < 738 then (if j = 737 then 0x79b7e7427e697c475062ffeaf52ed036863 else 0) else (if j = 738 then 0x7d76a66e98637af7cc8bffe944def93606b else 0)) else (if j < 740 then (if j = 739 then 0x7a78577aa7663ac7704affe904cef63487c else 0) else (if j = 740 then 0x7eb6667eb4603ab7f873ffe8040b183b481 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 356 then (if j < 325 then (if j < 320 then (if j < 311 then (if j = 304 then 0x803d0713e25f69b588d83ebff6e5ad6cded else 0) else (if j < 316 then (if j = 311 then 0x8037364e058ec54ffdddbd9986868651206 else 0) else (if j = 316 then 0x800017a68882da6c3cd26569097d7b9ed83 else 0))) else (if j < 322 then (if j < 321 then (if j = 320 then 0x800016baa282d75c153062e999818e9f56f else 0) else (if j = 321 then 0x800017c656869c19bd706467e9c18d9d97c else 0)) else (if j < 323 then (if j = 322 then 0x800016ae5b9459ba916d606859e99f9d96a else 0) else (if j = 323 then 0x800017ae908b957c9cde5fe929ad81a2977 else 0)))) else (if j < 351 then (if j < 327 then (if j < 326 then (if j = 325 then 0x80001756aa8751fba5615d29b9c18ba3567 else 0) else (if j = 326 then 0x800017ba579158b8cdba5e27da29999f16e else 0)) else (if j < 331 then (if j = 327 then 0x8000165a489e96aaa1965ce7fa1dad9f15e else 0) else (if j = 331 then 0x800017ee6592542a697d5ba84a158ea3d6d else 0))) else (if j < 353 then (if j < 352 then (if j = 351 then 0x8039955fc961ebaa4c0178f95459e561a00 else 0) else (if j = 352 then 0x803554a3a06fa4cc900178b604bdee65e04 else 0)) else (if j < 354 then (if j = 353 then 0x803ff56ff05ff1167c7a6dfed395d461218 else 0) else (if j = 354 then 0x803eb547ff5869998c4967bf03ddde5e21f else 0))))) else (if j < 431 then (if j < 419 then (if j < 417 then (if j < 416 then (if j = 356 then 0x803ff74f985ca9336daf5abec3f1d465a41 else 0) else (if j = 416 then 0x800016b66b9315e9add65ea82a01a9a015d else 0)) else (if j < 418 then (if j = 417 then 0x8000161ea1994ebbd19859a9a9f1a7a2d52 else 0) else (if j = 418 then 0x80001626be87cf4dc13a64e90929a1a2d65 else 0))) else (if j < 429 then (if j < 424 then (if j = 419 then 0x800015e26e9c91dcc15e5f2859adafa255c else 0) else (if j = 424 then 0x800014a60f81ab688ded681719526c8521c else 0)) else (if j < 430 then (if j = 429 then 0x800014e1da812aa945f567d75952668561d else 0) else (if j = 430 then 0x80001581bc89e958c9f96797f94e6a81a1f else 0)))) else (if j < 677 then (if j < 439 then (if j < 435 then (if j = 431 then 0x800014c5a09668c852366c17195a667ea29 else 0) else (if j = 435 then 0x800015815390e80922456cd7f9425f7ce2c else 0)) else (if j < 536 then (if j = 439 then 0x8000153d5f9ea5c82e707257c91e567963a else 0) else (if j = 536 then 0x803ff61e2296ae362d8c4b62078f356e9df else 0))) else (if j < 766 then (if j < 719 then (if j = 677 then 0x800015ce18cbd4d67a652a686d45208524b else 0) else (if j = 719 then 0x80001b8c7ff0948362d02c687e94ed7e23a else 0)) else (if j < 779 then (if j = 766 then 0x80367555d75ae19ffd54445ba88dc8dd9d4 else 0) else (if j = 779 then 0x80361579d35f60cffd4949db1849c7de1d7 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 0 16 := by
  exact threshold_segment 288 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 16 16 := by
  exact threshold_segment 288 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 32 16 := by
  exact threshold_segment 288 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 48 16 := by
  exact threshold_segment 288 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 64 16 := by
  exact threshold_segment 288 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 80 16 := by
  exact threshold_segment 288 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 96 16 := by
  exact threshold_segment 288 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 112 16 := by
  exact threshold_segment 288 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 128 16 := by
  exact threshold_segment 288 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 144 16 := by
  exact threshold_segment 288 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 160 16 := by
  exact threshold_segment 288 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 176 16 := by
  exact threshold_segment 288 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 192 16 := by
  exact threshold_segment 288 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 208 16 := by
  exact threshold_segment 288 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 224 16 := by
  exact threshold_segment 288 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 240 16 := by
  exact threshold_segment 288 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 256 16 := by
  exact threshold_segment 288 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 272 16 := by
  exact threshold_segment 288 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 288 16 := by
  exact threshold_segment 288 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 304 16 := by
  exact threshold_segment 288 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 320 16 := by
  exact threshold_segment 288 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 336 16 := by
  exact threshold_segment 288 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 352 16 := by
  exact threshold_segment 288 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 368 16 := by
  exact threshold_segment 288 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 384 16 := by
  exact threshold_segment 288 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 400 16 := by
  exact threshold_segment 288 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 416 16 := by
  exact threshold_segment 288 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 432 16 := by
  exact threshold_segment 288 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 448 16 := by
  exact threshold_segment 288 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 464 16 := by
  exact threshold_segment 288 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 288 oHint uHint (288+k)) 480 15 := by
  exact threshold_segment 288 oHint uHint 480 15 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 288 289 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row288

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
