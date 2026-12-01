module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Euclidean operator bound for the first seed's published normal Hessian
oq_supports: mub6
-/

set_option warningAsError true

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian

open Matrix

-- BEGIN generated integer matrices
def numerator : Matrix (Fin 21) (Fin 16) ℤ := ![
  ![-731029440, 86398379, -1270765493, -126558206, 86398379, 109328247, 157555913, 547988694, -1270765493, 157555913, -382205490, -537844550, -126558206, 547988694, -537844550, 953696204],
  ![-536359052, 1202860401, -49146482, -75075820, 1202860401, -167104885, -606905450, -619809301, -49146482, -606905450, 6536824, 151773090, -75075820, -619809301, 151773090, 687845081],
  ![111162063, 16578154, -371522149, -156539075, 16578154, 7893551, -639327836, -1252082150, -371522149, -639327836, -375659629, -367666023, -156539075, -1252082150, -367666023, 290837502],
  ![-185636630, 13434829, -31734489, 256600239, 13434829, 282720449, -129376252, -240239001, -31734489, -129376252, 887899716, 791927365, 256600239, -240239001, 791927365, -939069734],
  ![223257131, 1208966777, -40502420, 155502574, 1208966777, -273588935, -80563462, 346581465, -40502420, -80563462, 526277851, 183063242, 155502574, 346581465, 183063242, -528248960],
  ![369846246, 1012452236, 3047082, -375834793, 1012452236, -196416771, 233546086, 472698968, 3047082, 233546086, 95044361, 22960461, -375834793, 472698968, 22960461, -239243147],
  ![-515433465, -158642103, -1186853818, -36987907, -158642103, 52751624, 389486268, 517877485, -1186853818, 389486268, -566284943, -751011647, -36987907, 517877485, -751011647, 1000720382],
  ![99258540, 10073748, 313605154, -85941614, 10073748, 114193596, 240082020, 601420881, 313605154, 240082020, 34280693, 251493917, -85941614, 601420881, 251493917, -255144135],
  ![108566939, 206061013, 408416819, -582725684, 206061013, -214535072, 25349170, 882274191, 408416819, 25349170, 164069723, 141432724, -582725684, 882274191, 141432724, -117043097],
  ![416896971, -235915200, -184289892, 12558817, -235915200, -25227721, 335977141, 668099256, -184289892, 335977141, 256481673, -85788481, 12558817, 668099256, -85788481, -678134887],
  ![-556271465, -1208947453, -757860189, 782427081, -1208947453, 483691003, -295584676, -1352656428, -757860189, -295584676, 423714191, 192647682, 782427081, -1352656428, 192647682, -282844246],
  ![22177562, -410440580, -192434645, -87506319, -410440580, -4453813, -211919652, -640153995, -192434645, -211919652, 204674659, -23769851, -87506319, -640153995, -23769851, -176967216],
  ![-1014562560, -480276958, -7185532, 33667334, -480276958, 49995922, -7803266, -646893477, -7185532, -7803266, 1249402869, 913758404, 33667334, -646893477, 913758404, -150384764],
  ![-298402219, 347327498, -669991605, 537851981, 347327498, -98741671, 435771442, 500723075, -669991605, 435771442, 259861571, -183776919, 537851981, 500723075, -183776919, 105644849],
  ![75967662, -1104684342, 344445578, 685747221, -1104684342, -16875150, 196324096, -310205470, 344445578, 196324096, 1398844038, 696630242, 685747221, -310205470, 696630242, -1412463086],
  ![424916760, 387424573, 208197262, -212393497, 387424573, -129379950, 190817620, 598738682, 208197262, 190817620, 548935254, 302448146, -212393497, 598738682, 302448146, -845828409],
  ![482263012, 1484467, 272468905, -264236065, 1484467, -69518773, 572484801, 1137194128, 272468905, 572484801, -1062134880, -653715415, -264236065, 1137194128, -653715415, 587004059],
  ![272307571, -902231367, 316518023, -340363667, -902231367, 207087870, 103885577, -301579785, 316518023, 103885577, -358271746, -39464767, -340363667, -301579785, -39464767, -42675289],
  ![-221495799, 455130456, -94433732, 180752794, 455130456, -317132499, -343947204, -274462802, -94433732, -343947204, 779260727, 226338704, 180752794, -274462802, 226338704, -275612929],
  ![-565918172, 904394497, -845883464, 19195176, 904394497, -101327525, -461934081, -317349449, -845883464, -461934081, 607240617, 151017659, 19195176, -317349449, 151017659, 37643330],
  ![-523725303, 203019174, -806882806, 513333118, 203019174, -56187134, 241043865, 474152349, -806882806, 241043865, 162060895, -248966416, 513333118, 474152349, -248966416, 348667626]]

def slackNumerator : Matrix (Fin 16) (Fin 16) ℤ := ![
  ![5263800721, -20135270, -646175566, 245807091, -20135270, 74487851, -160894004, -416219576, -646175566, -160894004, 343044088, 107297191, 245807091, -416219576, 107297191, 373505989],
  ![0, 4742564780, 143415918, 313023013, -1960395220, 394569882, 185898027, -642538399, 143415918, 185898027, 86588348, 126604633, 313023013, -642538399, 126604633, -371747882],
  ![0, 0, 5011306833, 299761482, 191828438, 71541473, -52907555, -148410617, -1332192593, -52907555, -159251, -381529659, 299761482, -148410617, -381529659, 681090432],
  ![0, 0, 0, 5385833096, 378897363, -107799933, 12820308, 379062433, 353062702, 12820308, -444506374, -150759012, -516544763, 379062433, -150759012, 219195468],
  ![0, 0, 0, 0, 4297488792, 621736947, 291183687, -1028988272, 252028362, 291183687, 174253177, 227792618, 520395868, -1028988272, 227792618, -629557495],
  ![0, 0, 0, 0, 0, 5523037351, -42563483, 369774388, 60689085, -42563483, -3433346, -54698263, -173785766, 369774388, -54698263, 91981435],
  ![0, 0, 0, 0, 0, 0, 5413979382, -628265245, -75905133, -457713098, 169096821, 138239664, -15378229, -628265245, 138239664, 69121971],
  ![0, 0, 0, 0, 0, 0, 0, 4448665719, -199176814, -829232976, 732005585, 585731582, 635572789, -2697122260, 585731582, -373381368],
  ![0, 0, 0, 0, 0, 0, 0, 0, 4806367791, -127092975, 56353135, -477270831, 434574720, -296122841, -477270831, 900278357],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 5328967209, 301568715, 232080799, 92320530, -1119008230, 232080799, 39531463],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4757580689, -1151589844, -678894410, 1173895389, -1151589844, 1299652367],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5075145422, -390896747, 1114397474, -1188561206, 1316718624],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5217671979, 1151131907, -469263410, 551566418],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2689102687, 2796636574, -2225725568],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4037702198, 3648341040],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 144226668]]
-- END generated integer matrices

abbrev I := Fin 16
def scale : ℤ := 2^32
def center : ℤ := 5377 * 2^20
def gramNum (i j : I) : ℤ :=
  (∑ k, numerator k i * numerator k j) + ∑ k, slackNumerator k i * slackNumerator k j

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem gram_defect : ∀ i j : I, |gramNum i j - (if i=j then center^2 else 0)| ≤ 2^37 := by
  decide +kernel

/-- The release's 21 by 16 rational proposal in the order of the seed's normal coordinates. -/
noncomputable def proposal : Matrix (Fin 21) I ℝ := fun k j => (numerator k j : ℝ) / scale
private noncomputable def slack : Matrix I I ℝ := fun k j => (slackNumerator k j : ℝ) / scale
private noncomputable def defect : Matrix I I ℝ :=
  proposalᵀ * proposal + slackᵀ * slack - (5377 / 4096 : ℝ) ^ 2 • (1 : Matrix I I ℝ)

private theorem divGram {n : ℕ} (m : Matrix (Fin n) I ℤ) (i j : I) :
    let a : Matrix (Fin n) I ℝ := fun k l => (m k l : ℝ)/scale
    (aᵀ*a) i j = ((∑ k, m k i*m k j : ℤ):ℝ)/(scale:ℝ)^2 := by
  change (∑ k, ((m k i : ℝ)/scale)*((m k j : ℝ)/scale)) = _
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem entry_bound (i j : I) : |defect i j| ≤ 1/(2:ℝ)^27 := by
  have hn := gram_defect i j
  have hs : (0:ℝ)<(scale:ℝ)^2 := by norm_num [scale]
  have hnum : |(gramNum i j : ℝ) - (if i=j then (center:ℝ)^2 else 0)| ≤ (2:ℝ)^37 := by
    push_cast at *
    exact_mod_cast hn
  have raw : defect i j = ((gramNum i j : ℝ) - (if i=j then (center:ℝ)^2 else 0)) /
      (scale:ℝ)^2 := by
    have hp : (proposalᵀ*proposal) i j = ((∑ k, numerator k i*numerator k j : ℤ):ℝ)/(scale:ℝ)^2 := divGram numerator i j
    have hl : (slackᵀ*slack) i j = ((∑ k, slackNumerator k i*slackNumerator k j : ℤ):ℝ)/(scale:ℝ)^2 := divGram slackNumerator i j
    simp only [defect,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      hp,hl,gramNum,Int.cast_add,Matrix.one_apply]
    by_cases hij : i=j <;> simp [hij,scale,center] <;> ring
  rw [raw,abs_div,abs_of_pos hs]
  apply (div_le_iff₀ hs).mpr
  calc
    _ ≤ (2:ℝ)^37 := hnum
    _ = _ := by norm_num [scale]

private theorem energy_eq {n : ℕ} (a : Matrix (Fin n) I ℝ) (x : I → ℝ) :
    (∑ k, ((a*ᵥx) k)^2) = x ⬝ᵥ ((aᵀ*a)*ᵥx) := by
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec]
  simp [dotProduct,pow_two]

theorem squared_operator_bound (x : I → ℝ) :
    (∑ k, ((proposal*ᵥx) k)^2) ≤ (13129/10000:ℝ)^2 * ∑ i, (x i)^2 := by
  let s : ℝ := ∑ i, |x i|
  let ε : ℝ := 1/2^27
  have row (i : I) : |(defect*ᵥx) i| ≤ ε*s := by
    change |∑ j, defect i j*x j| ≤ _
    calc
      _ ≤ ∑ j, |defect i j*x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, ε*|x j| := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (entry_bound i j) (abs_nonneg _)
      _ = _ := (Finset.mul_sum ..).symm
  have err : x ⬝ᵥ (defect*ᵥx) ≤ ε*s^2 := by
    calc
      _ ≤ ∑ i, |x i*(defect*ᵥx) i| := Finset.sum_le_sum fun _ _ => le_abs_self _
      _ ≤ ∑ i, |x i| *(ε*s) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (row i) (abs_nonneg _)
      _ = s*(ε*s) := (Finset.sum_mul ..).symm
      _ = _ := by ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _:I => (1:ℝ)) (fun i => |x i|)
  have mean : s^2 ≤ 16*∑ i, (x i)^2 := by
    simpa only [s,one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat,mul_one,sq_abs] using cs
  have rem : x ⬝ᵥ (defect*ᵥx) =
      (∑ k, ((proposal*ᵥx) k)^2) + (∑ k, ((slack*ᵥx) k)^2) -
      (5377/4096:ℝ)^2 * ∑ i, (x i)^2 := by
    simp only [defect,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
      Matrix.one_mulVec,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,energy_eq]
    congr 2
    simp [dotProduct,pow_two]
  have hslack : 0 ≤ ∑ k, ((slack*ᵥx) k)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  dsimp [ε] at err
  linarith only [err, mean, rem, hslack, hn]

/-- Euclidean spectral bound on the actual seed-0 dyadic coordinate proposal. -/
theorem operator_bound (x : I → ℝ) :
    Real.sqrt (∑ k, ((proposal*ᵥx) k)^2) ≤
      (13129/10000:ℝ) * Real.sqrt (∑ i, (x i)^2) := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact squared_operator_bound x

#print axioms gram_defect
#print axioms operator_bound

open Lean in
run_cmd do
  for n in #[``gram_defect, ``operator_bound] do
    for a in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} imports {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian
