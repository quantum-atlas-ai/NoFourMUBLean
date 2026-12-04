module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCRoundedSupport
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoTerminalMembership
import Lean.Util.CollectAxioms

/-!
# A removed unbiasedness edge of seed 0: actual continuous labels 13 and 330
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0SupportEdge

open StageCSupport StageCTerminal TaoLinearEdge TaoQuadratic

def first : ℕ := 217173016911
def second : ℕ := 119317914143
def radius : ℚ := 4458670145098449 / 144115188075855872
def digitsOf (u : ℕ) (j : Fin 5) : ℕ := u/192^j.val%192/2
def indices : Fin 6 → Fin 576 := midpointIndices (digitsOf first) (digitsOf second)

private theorem centerData : ∀ u ∈ [first,second], ∀ j : Fin 5,
    digit u j.succ = 2*(digitsOf u j : ℤ) + 1 := by decide +kernel

private theorem original_midpoint (u : ℕ) (hu : u ∈ [first,second]) (i : Fin 6) :
    phase u i = clusterMidpoint (digitsOf u) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [phase, digit, clusterMidpoint]
  · change (digit u j.succ : ℝ)/192 = _
    rw [centerData u hu j]
    simp [clusterMidpoint]

private theorem phase_diff (i : Fin 6) :
    phasor (phase second i-phase first i) = gridPhase indices i := by
  rw [original_midpoint first (by simp),original_midpoint second (by simp)]
  exact index_phase _ _ (by decide +kernel) i

private theorem numeric : 12/10^8 ≤ (152/100 : ℚ) ∧
    roundedScore indices ≤ (152/100-12/10^8)^2 ∧
    (0 : ℚ) ≤ 149/100 ∧ gradUpperSq indices ≤ (149/100)^2 := by decide +kernel

theorem physical_difference (h : Fin 6 → ℝ)
    (hh : Real.sqrt (∑ i, h i^2) ≤ 2*Real.pi*(2*(radius:ℝ))) :
    Complex.normSq (∑ i, gridPhase indices i * rot (h i)) ≠ 6 := by
  obtain ⟨n, g⟩ := rounded_bounds indices (152/100) (149/100) numeric.1 numeric.2.1 numeric.2.2.1 numeric.2.2.2
  norm_num at n g
  have t : Real.sqrt (∑ i, h i^2) ≤ 39/100 := by
    have hrad : (2*(radius:ℝ)) < 619/10000 := by norm_num [radius]
    have hprod := mul_le_mul (by linarith [Real.pi_lt_d2] : 2*Real.pi ≤ 2*(315/100)) hrad.le
      (by norm_num [radius] : (0:ℝ) ≤ 2*radius) (by norm_num)
    linarith
  intro hu
  have support := necessary_unbiased (gridPhase indices) (fun _ => Complex.norm_exp_I_mul_ofReal _) h
    (39/100) t hu
  have score : Complex.normSq (∑ i, gridPhase indices i) ≤ (152/100 : ℝ)^2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr (by linarith only [n])
  have low := le_abs_self (6 - Complex.normSq (∑ i, gridPhase indices i))
  linarith only [low, support, score, n, g]

/-- Finite-index version of the original cycle-radius label; the same argument
also allows noncentred offsets and both unfixed global phases. -/
def InSeedLabel (c : ℕ) (w : Fin 6 → ℂ) : Prop :=
  ∃ (g : ℂ) (x : Fin 6 → ℝ), ‖g‖ = 1 ∧ Real.sqrt (∑ i, x i^2) ≤ (radius : ℝ) ∧
    ∀ i, w i = g * phasor (phase c i + x i)

theorem labels13_330_not_unbiased (w v : Fin 6 → ℂ) (hw : InSeedLabel first w) (hv : InSeedLabel second v) :
    Complex.normSq (∑ i, star (w i) * v i) ≠ 6 := by
  obtain ⟨g₁,x,h₁,hx,wx⟩ := hw
  obtain ⟨g₂,y,h₂,hy,vy⟩ := hv
  let h := fun i => 2*Real.pi*(y i-x i)
  have bn : Real.sqrt (∑ i, (y i-x i)^2) ≤ 2*(radius:ℝ) := by
    have add := length_add y (fun i => -x i)
    simp only [← sub_eq_add_neg, neg_sq] at add
    linarith
  have scaled : Real.sqrt (∑ i, h i^2) ≤ 2*Real.pi*(2*(radius:ℝ)) := by
    have e : (∑ i, h i^2) = (2*Real.pi)^2 * ∑ i, (y i-x i)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_pow (2*Real.pi) (y i-x i) 2
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2*Real.pi)]
    exact mul_le_mul_of_nonneg_left bn (by positivity)
  have term (i : Fin 6) : star (w i)*v i = (star g₁*g₂) * (gridPhase indices i * rot (h i)) := by
    have ro : rot (h i) = phasor (y i-x i) := by unfold rot phasor; exact congrArg Complex.exp (mul_comm _ _)
    rw [wx, vy, star_mul', star_phasor, ← phase_diff, ro, ← phasor_add]
    have e : (phase second i - phase first i) + (y i-x i) =
        -(phase first i + x i) + (phase second i + y i) := by ring
    rw [e, phasor_add (-(phase first i + x i)) _]
    ring
  have unit : Complex.normSq (star g₁*g₂) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, norm_star, h₁, h₂]
    norm_num
  simp only [term, ← Finset.mul_sum, Complex.normSq_mul, unit, one_mul]
  exact physical_difference h scaled

#print axioms labels13_330_not_unbiased
run_cmd
  for ax in (← Lean.collectAxioms ``labels13_330_not_unbiased) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the real source-label exclusion: {ax}"

end QatlibOpenQuestions.MUB6.Seed0SupportEdge
