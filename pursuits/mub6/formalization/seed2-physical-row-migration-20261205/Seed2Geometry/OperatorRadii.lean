import KernelAtlas.Seed2Check.PhysicalPairs.Input
import Lean.Util.CollectAxioms
import MUB6Joint.SeedReplay.Seed0002.Data
import KernelAtlas.Tangent2L
import KernelAtlas.E0K

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed2Geometry
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas
/-- The high-precision table of `exp(−i P)` (`p = 64`, Taylor order 60), on the same centre as `NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab`. -/
def tabN : Tab where
  p := 64
  nT := 60
  EUL := []
  EPL := [[(18311928856189384564, -2226124095102741887), (17118004016283661691, -6874322178908615226), (17792675281745200138, -4868580207751724649), (17371494661518395362, 6205927823120113763), (18032923557905237416, 3885361614532780777), (18023594065292485814, 3928412388038194251)], [(16062849409503490537, 9070128762512240589), (13022714800011652984, 13064886764090070616), (-15686040948287327479, 9707238860231660311), (18284514969593766735, 2441081573327675379), (-7462693525776308092, -16869812454834073795), (-8240860959744974153, -16503653461070055047)], [(17934117516554693563, -4318540936861033639), (-2135756531714331361, 18322688420594234232), (-11041104760140212467, -14777563148115713764), (-5854708627483051350, -17492991562571965882), (17535142013308032875, 5727229827242658410), (-12831056092506975972, 13253164394659792973)], [(17607307489577907130, -5501371637000376406), (-12692773437307843904, -13385659094348357288), (-4337352601924807900, 17929577221103529477), (-14204837248206367356, 11768813265274771134), (17109623527588303583, 6895154071167317873), (-7818445118154258743, -16707910786670735109)], [(17138363200381488598, -6823406314499235738), (-14924929815976358566, -10841071760168288966), (-15612831392267450472, -9824554078306378153), (8168288173075441040, 16539692719108609160), (-18413163248551596605, 1112558359425372927), (5308376004327024077, 17666451571201940776)], [(15962605723923873265, 9245408883521121014), (-17057660000346991281, 7022720429683980014), (14528334918020029833, 11367051131704229142), (-10001886128849872349, -15499827121179738441), (-7759531622568754797, -16735352877047259051), (18045818988014414526, 3825020780696083416)]]
  PqL := NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab.PqL
  epsU := 0
  epsP := ((1 : ℚ) / 1099511627776)

def e0q : ℚ := ((73 : ℚ) / 1099511627776)

private def epRowN (j : I6) : Bool :=
  allI6 fun i => decide (tabN.ep j i = cisRound (-tabN.pq j i) tabN.nT tabN.p) &&
    decide (|(-tabN.pq j i)| / (tabN.nT + 1) ≤ 1 / 2) &&
    decide (cisRem (-tabN.pq j i) tabN.nT + 1 / 2 ^ tabN.p ≤ tabN.epsP)

private theorem ep0N : epRowN (.inl 0) = true := by decide +kernel
private theorem ep1N : epRowN (.inl 1) = true := by decide +kernel
private theorem ep2N : epRowN (.inl 2) = true := by decide +kernel
private theorem ep3N : epRowN (.inr 0) = true := by decide +kernel
private theorem ep4N : epRowN (.inr 1) = true := by decide +kernel
private theorem ep5N : epRowN (.inr 2) = true := by decide +kernel

private theorem ep_okN : epB tabN = true := by
  change (((((epRowN (.inl 0) && epRowN (.inl 1)) && epRowN (.inl 2)) &&
    epRowN (.inr 0)) && epRowN (.inr 1)) && epRowN (.inr 2)) = true
  simp only [ep0N,ep1N,ep2N,ep3N,ep4N,ep5N, Bool.and_true]

theorem e0OK_ : e0OK tabN e0q = true := by
  simp only [e0OK,ep_okN]
  decide +kernel

/-- The source centre, not the SC175 centre, has the published operator bound. -/
theorem source_op (z : I6 → ℂ) :
    cnorm (Qop ((1 / (2 * Real.pi)) • Pmat NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab.pq) z) ≤ (NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq.Kbar : ℝ) * cnorm z := by
  have eq : tabN.pq = NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab.pq := by funext i j; rfl
  rw [← eq]
  exact opnorm_sound e0OK_ (by decide +kernel : 1 + e0q/4 ≤ NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq.Kbar^2)
    (by decide +kernel : 0 ≤ NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq.Kbar) z

#print axioms source_op
run_cmd do
  for ax in ← Lean.collectAxioms ``source_op do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"


open NoFourMUBs.KernelAtlas

def rPublished : ℚ := (3602879701896397 : ℚ) / 36028797018963968
def nPublished : ℚ := (5433235584990809 : ℚ) / 576460752303423488
def colPublished : ℚ := (5309445208389135143984041577565 : ℚ) / 81129638414606681695789005144064
def fullPublished : ℚ := (8877623771343183603598642014249 : ℚ) / 81129638414606681695789005144064

private theorem castPiLo : (piLo : ℝ) ≤ Real.pi := by
  have := Real.pi_gt_d20
  unfold piLo
  push_cast
  norm_num at this ⊢
  linarith

private theorem cycleRadius_le (a B : ℚ) (nonneg : 0 ≤ B) (h : a ≤ B * (2 * piLo)) :
    (a : ℝ) / (2 * Real.pi) ≤ (B : ℝ) := by
  have lo : (a : ℝ) ≤ (B : ℝ) * (2 * (piLo : ℝ)) := by exact_mod_cast h
  apply (div_le_iff₀ (show (0 : ℝ) < 2 * Real.pi by positivity)).mpr
  exact lo.trans (mul_le_mul_of_nonneg_left (by linarith [castPiLo]) (Rat.cast_nonneg.mpr nonneg))

/-- The full-frame and column radii and both chart radii lie within their checked bounds. -/
theorem bounds :
    (rPublished : ℝ) / (2 * Real.pi) ≤ (NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tq2.rHbar : ℝ) ∧
    (nPublished : ℝ) / (2 * Real.pi) ≤ (NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tq2.nbar : ℝ) ∧
    (colPublished : ℝ) / (2 * Real.pi) ≤ (NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq.rbar : ℝ) ∧
    (fullPublished : ℝ) / (2 * Real.pi) ≤ (NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq.rFbar : ℝ) := by
  refine ⟨cycleRadius_le _ _ ?_ ?_, cycleRadius_le _ _ ?_ ?_,
    cycleRadius_le _ _ ?_ ?_, cycleRadius_le _ _ ?_ ?_⟩ <;> decide +kernel

#print axioms bounds
run_cmd do
  for ax in ← Lean.collectAxioms ``bounds do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"



end NoFourMUBs.KernelAtlas.Seed2Geometry
