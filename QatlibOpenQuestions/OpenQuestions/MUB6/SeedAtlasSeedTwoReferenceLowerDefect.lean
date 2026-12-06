module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericLowerDefect
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoDirectBoxData
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 7000000
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed2
open NormalGram (K N lift)
open NormalGram.Seed0 (length)
open ExactCenterGram.Seed2.DirectBox (refNum ref_binding)

def factorInt : Matrix N N ℤ := Matrix.of ![
  ![2581505, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-311207, 2552328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![94152, -421350, 2765842, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![10489, -61071, 189729, 2769855, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![336501, 2560, 260730, -169215, 2691424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![56638, -239562, 71084, -79314, -287155, 2866975, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-1004550, 392739, 30323, 246025, 89906, 456594, 2128790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-437014, -449761, 251890, -369557, 146788, 78236, 124963, 2683513, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![100843, 241471, 537561, 319326, -314891, -69823, -168586, -111735, 2635820, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-172997, 441300, 182442, -296785, -346031, 121089, -788541, -431262, -523154, 2490216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-335796, 151366, -546008, -341276, 692042, 573598, -224454, -124925, 1185670, 363673, 1834611, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![162032, 283802, -490273, 76511, -102772, 312227, -239052, 433782, 458100, 82806, -737685, 2859548, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![220708, -515604, 87075, -140299, 362364, 89614, 389070, -478714, -388125, 13227, -596139, 315343, 1942030, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-608159, -270011, 558752, 132339, -89618, -415232, -191910, -161877, 518346, 131473, -276734, 230248, 54488, 2659383, 0, 0, 0, 0, 0, 0, 0],
  ![512873, 665466, 638355, -547965, 57828, 80274, 1135867, 189062, 210666, -97027, -930449, -429859, -881945, -235785, 1197970, 0, 0, 0, 0, 0, 0],
  ![313702, 619005, 219368, -318197, -501373, -47681, 350775, -42840, -269883, -542796, 1033316, 286765, 468178, 282632, -281368, 2239233, 0, 0, 0, 0, 0],
  ![-36458, 449207, 356866, 525919, 393986, -42193, -125113, 71119, -8911, -298247, 427474, 510080, 577815, -102558, 925495, -702734, 1607166, 0, 0, 0, 0],
  ![95261, 287207, 193505, 147283, 408768, 182771, 241811, 362248, -200883, 431165, 90058, -65702, -349618, 271668, -856195, 614687, 997665, 2085318, 0, 0, 0],
  ![219414, -176745, -115402, 35312, -300646, 60177, 587858, 547834, -155231, 33310, 273855, 310809, -926982, 74476, -1095479, -830332, 120804, 16236, 1758196, 0, 0],
  ![-358366, -995780, -237745, -608, -405854, -330663, -129269, 106361, -335509, 253853, 237190, 222465, -808941, -364307, 1064616, 463136, 1051127, 199160, -508312, 1376798, 0],
  ![-376789, 170850, 167245, 20206, -189881, -12839, -871681, 434458, -180128, -340742, 329459, 202650, 330265, -856390, 1077238, 100459, -939110, 1152797, 1175112, -796756, 551256]
]
def factorScale : ℤ := 2^20
def defectNum (i j : N) : ℤ :=
  1600*((∑ k : K, refNum k i*refNum k j*256^2)-(∑ k : N, factorInt i k*factorInt j k))-
    (if i=j then 961*factorScale^2 else 0)
def defectCheck (i j : N) : Bool := decide (100000*|defectNum i j|≤1600*factorScale^2)

theorem defect_checked : ∀ i j, defectCheck i j=true := by decide +kernel

noncomputable def roundedFactor : Matrix N N ℝ := fun i j => (factorInt i j:ℝ)/(factorScale:ℝ)

private theorem reference_gram_entry (i j : N) :
    ((lift reference)ᵀ * lift reference) i j =
      ((∑ k : K, refNum k i*refNum k j*256^2 : ℤ):ℝ)/(factorScale:ℝ)^2 := by
  change (∑ k : K, (reference k i:ℝ)*(reference k j:ℝ)) = _
  simp only [ref_binding,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat,Int.cast_sum,Int.cast_mul,
    Int.cast_pow,Int.cast_ofNat,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  norm_num [factorScale]
  ring

private theorem factor_gram_entry (i j : N) :
    (roundedFactor*roundedFactorᵀ) i j =
      ((∑ k : N, factorInt i k*factorInt j k : ℤ):ℝ)/(factorScale:ℝ)^2 := by
  change (∑ k : N, ((factorInt i k:ℝ)/(factorScale:ℝ))*((factorInt j k:ℝ)/(factorScale:ℝ))) = _
  simp only [Int.cast_sum,Int.cast_mul,Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem defect_binding (i j : N) :
    ((lift reference)ᵀ*lift reference-roundedFactor*roundedFactorᵀ-
      (31/40:ℝ)^2 • (1:Matrix N N ℝ)) i j =
    (defectNum i j:ℝ)/(1600*(factorScale:ℝ)^2) := by
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    reference_gram_entry,factor_gram_entry,defectNum,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat]
  by_cases e : i=j <;> simp [e,factorScale] <;> ring

theorem defect_bound (i j : N) :
    |((lift reference)ᵀ*lift reference-roundedFactor*roundedFactorᵀ-
      (31/40:ℝ)^2 • (1:Matrix N N ℝ)) i j|≤1/100000 := by
  rw [defect_binding,abs_div,abs_of_pos (show (0:ℝ)<1600*(factorScale:ℝ)^2 by norm_num [factorScale])]
  apply (div_le_iff₀ (show (0:ℝ)<1600*(factorScale:ℝ)^2 by norm_num [factorScale])).mpr
  have t : (100000:ℤ)*|defectNum i j|≤1600*factorScale^2 := of_decide_eq_true (defect_checked i j)
  have v : (100000:ℝ)*|(defectNum i j:ℝ)|≤1600*(factorScale:ℝ)^2 := by exact_mod_cast t
  linarith only [v]

theorem reference_expands (x : N→ℝ) : (77/100:ℝ)*length x ≤ length (lift reference*ᵥx) :=
  GenericLowerDefect.expands_of_defect (lift reference) roundedFactor (31/40) (77/100) (1/100000)
    (by norm_num) (by norm_num) defect_bound (by norm_num) x

#print axioms reference_expands
run_cmd do
  for n in [``defect_checked,``defect_bound,``reference_expands] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed2
