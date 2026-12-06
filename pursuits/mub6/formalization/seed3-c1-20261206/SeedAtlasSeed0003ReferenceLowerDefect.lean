module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericLowerDefect
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003JacobianMassData
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 7000000
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed3
open NormalGram (K N lift)
open NormalGram.Seed0 (length)
open ExactCenterGram.Seed3.JacobianMass (refNum ref_binding)

def factorInt : Matrix N N ℤ := Matrix.of ![
  ![2614219, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-297591, 2553126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![130550, -427885, 2788950, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![11659, -72777, 171617, 2808210, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![342402, -32373, 241366, -165449, 2723726, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![59271, -228945, 90073, -53152, -335205, 2871601, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-1019595, 395117, 46679, 241201, 112416, 442554, 2159656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-443094, -445628, 267961, -336376, 137828, 81311, 81300, 2709818, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![100853, 264381, 520866, 360716, -279190, -64824, -177715, -118957, 2633706, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-197689, 433487, 169810, -272406, -321624, 95692, -777540, -440881, -518850, 2529968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-318630, 150419, -527769, -333760, 665230, 610483, -221212, -108641, 1180625, 353838, 1833903, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![182544, 297533, -460636, 52800, -112479, 308267, -196560, 424322, 408499, 110195, -672014, 2908180, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![221704, -504671, 66017, -121474, 356505, 110415, 398273, -459199, -390125, 27337, -606650, 312344, 1973903, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-603441, -261479, 541689, 130175, -85744, -424916, -204699, -206709, 552342, 121767, -325274, 238666, 45963, 2656791, 0, 0, 0, 0, 0, 0, 0],
  ![493943, 654138, 631548, -567653, 65598, 80560, 1104456, 192164, 225526, -72899, -975852, -448682, -883567, -244098, 1213783, 0, 0, 0, 0, 0, 0],
  ![301061, 604598, 210791, -294153, -472734, -55284, 343913, -2964, -267186, -491218, 1045257, 240560, 487414, 286076, -165066, 2295154, 0, 0, 0, 0, 0],
  ![-50443, 433240, 380699, 506909, 362028, -28092, -147959, 38300, -52119, -312798, 466844, 541775, 509438, -111488, 1062309, -791356, 1496965, 0, 0, 0, 0],
  ![110704, 278902, 190252, 167766, 407193, 164432, 264938, 359801, -214814, 437445, 117742, -56493, -349440, 299415, -752346, 568176, 1127807, 2068428, 0, 0, 0],
  ![237743, -191013, -123897, 68253, -273899, 50076, 591298, 602439, -112981, 88057, 230556, 264722, -956780, 96738, -1029810, -670412, 279860, -82327, 1849442, 0, 0],
  ![-330942, -982392, -243615, -15605, -446605, -344338, -132581, 141492, -315291, 230289, 225364, 207369, -741732, -369121, 1066193, 406456, 986955, 159094, -622062, 1476641, 0],
  ![-404319, 177105, 171795, 22819, -155063, -12386, -868989, 390462, -209352, -333073, 245586, 227566, 289181, -876949, 975069, 78831, -1009159, 1196031, 1247825, -520723, 753297]
]
def factorScale : ℤ := 2^20
def defectNum (i j : N) : ℤ :=
  160000*((∑ k : K, refNum k i*refNum k j*256^2)-(∑ k : N, factorInt i k*factorInt j k))-
    (if i=j then 83521*factorScale^2 else 0)
def defectCheck (i j : N) : Bool := decide (100000*|defectNum i j|≤160000*factorScale^2)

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
      (289/400:ℝ)^2 • (1:Matrix N N ℝ)) i j =
    (defectNum i j:ℝ)/(160000*(factorScale:ℝ)^2) := by
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    reference_gram_entry,factor_gram_entry,defectNum,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat]
  by_cases e : i=j <;> simp [e,factorScale] <;> ring

theorem defect_bound (i j : N) :
    |((lift reference)ᵀ*lift reference-roundedFactor*roundedFactorᵀ-
      (289/400:ℝ)^2 • (1:Matrix N N ℝ)) i j|≤1/100000 := by
  rw [defect_binding,abs_div,abs_of_pos (show (0:ℝ)<160000*(factorScale:ℝ)^2 by norm_num [factorScale])]
  apply (div_le_iff₀ (show (0:ℝ)<160000*(factorScale:ℝ)^2 by norm_num [factorScale])).mpr
  have t : (100000:ℤ)*|defectNum i j|≤160000*factorScale^2 := of_decide_eq_true (defect_checked i j)
  have v : (100000:ℝ)*|(defectNum i j:ℝ)|≤160000*(factorScale:ℝ)^2 := by exact_mod_cast t
  linarith only [v]

theorem reference_expands (x : N→ℝ) : (18/25:ℝ)*length x ≤ length (lift reference*ᵥx) :=
  GenericLowerDefect.expands_of_defect (lift reference) roundedFactor (289/400) (18/25) (1/100000)
    (by norm_num) (by norm_num) defect_bound (by norm_num) x

#print axioms reference_expands
run_cmd do
  for n in [``defect_checked,``defect_bound,``reference_expands] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed3
