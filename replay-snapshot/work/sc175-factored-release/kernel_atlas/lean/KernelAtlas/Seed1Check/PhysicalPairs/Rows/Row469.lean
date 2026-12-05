import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row469

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x5e3299e07369666ffd19e31d982cd6a3129 else 0) else (if j = 609 then 0x5e70ca24536ba51ffd33e01e57dcf49d138 else 0)) else (if j < 611 then (if j = 610 then 0x5cf36a309670236ffcf4ea5ba84cc2ac911 else 0) else (if j < 612 then (if j = 611 then 0x5d72aa30806d23affd13e75c0800dea8d1e else 0) else (if j = 612 then 0x5a73eaa45f6be58ffcffe7dc27d8cfb0d11 else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x59349b448f74a22ffcb8efdb57d8a9b790a else 0) else (if j < 615 then (if j = 614 then 0x5933bb309277208ffcc9f05a979cc8b4d10 else 0) else (if j = 615 then 0x58f2da9caa7ba08ffcc4f0dad7e0d4a951b else 0))) else (if j < 617 then (if j = 616 then 0x59f25a7c7a72e4fffcdce95d17acdda1937 else 0) else (if j < 618 then (if j = 617 then 0x57722a287373637ffd0ded5cc810ee9c917 else 0) else (if j = 618 then 0x4db5ec5caa8997ef4cd1ffdb972cb2b80e6 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 744 then (if j < 741 then (if j < 672 then (if j = 551 then 0x80368ffd278056c50627d02258e9954cd9f else 0) else (if j < 710 then (if j = 672 then 0x803ff53deabe1599de07c2232706546491d else 0) else (if j = 710 then 0x803ff5daeaa78b7652b8816d04aebc6fd81 else 0))) else (if j < 742 then (if j = 741 then 0x800019794da11af7464e9b9f1a8d2f9656e else 0) else (if j < 743 then (if j = 742 then 0x800019a92d969a4782889cdefa792f98d66 else 0) else (if j = 743 then 0x800019f179a01847c2159f5fba493b9296a else 0)))) else (if j < 753 then (if j < 745 then (if j = 744 then 0x800019e14f9819f6de829d9f3a753393d70 else 0) else (if j < 752 then (if j = 745 then 0x8009affc2a68a1c5daa5991c2696066f25c else 0) else (if j = 752 then 0x80001925799b1ac7fe249adf9a39439716a else 0))) else (if j < 757 then (if j < 755 then (if j = 753 then 0x80001935a59e5a786dd39ba01a014a94d6f else 0) else (if j = 755 then 0x8000199d839716f8a6209d9fda2d4a97558 else 0)) else (if j < 758 then (if j = 757 then 0x80001985ba9e976819ef9be07a195491566 else 0) else (if j = 758 then 0x800019dd5b9b17677e6a9c9f7a8d3b9515e else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 469 oHint uHint (469+k)) 304 10 := by
  decide +kernel


theorem checked : Rows 469 470 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row469

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
