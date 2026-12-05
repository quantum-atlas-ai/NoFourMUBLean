module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoTerminalMembership
import Mathlib.Tactic.FieldSimp
import Lean.Util.CollectAxioms

/-!
# Continuous phases in a retained Tao box lie in its published label

The two real cube inequalities below are from NoFourMUBS, commit
827b48379bf52fc0272654afe54f682f7eb77036, StageC/Bins.lean, under the MIT
license, copyright (c) 2026 Joseph Tindall and Mateo Cárdenes Wuttig.
The source and license are archived under pursuits/mub6/sources/no-four-mubs.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoTerminalBox

open TaoLinearEdge TaoTerminal TaoStageCTerminal

/-- `−2 Σ_{i<j} y_i y_j ≤ 4` on `[−1, 1]⁵`: a convex combination of its vertex values `5 − (Σv)² ≤ 4`. -/
lemma neg_two_pairs_le (y1 y2 y3 y4 y5 : ℝ) (p1 : 0 ≤ 1 + y1) (m1 : 0 ≤ 1 - y1) (p2 : 0 ≤ 1 + y2)
    (m2 : 0 ≤ 1 - y2) (p3 : 0 ≤ 1 + y3) (m3 : 0 ≤ 1 - y3) (p4 : 0 ≤ 1 + y4) (m4 : 0 ≤ 1 - y4)
    (p5 : 0 ≤ 1 + y5) (m5 : 0 ≤ 1 - y5) :
    -2 * (y1*y2+y1*y3+y1*y4+y1*y5+y2*y3+y2*y4+y2*y5+y3*y4+y3*y5+y4*y5) ≤ 4 := by
  linarith [(mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 p2) p3) p4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 p2) p3) p4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 p2) p3) m4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 p2) p3) m4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 p2) m3) p4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 p2) m3) p4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 p2) m3) m4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 p2) m3) m4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 m2) p3) p4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 m2) p3) p4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 m2) p3) m4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 m2) p3) m4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 m2) m3) p4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 m2) m3) p4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 m2) m3) m4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 m2) m3) m4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 p2) p3) p4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 p2) p3) p4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 p2) p3) m4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 p2) p3) m4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 p2) m3) p4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 p2) m3) p4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 p2) m3) m4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 p2) m3) m4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 m2) p3) p4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 m2) p3) p4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 m2) p3) m4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 m2) p3) m4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 m2) m3) p4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 m2) m3) p4) m5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 m2) m3) m4) p5),
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg m1 m2) m3) m4) m5)]

/-- `6Σd² − (Σd)² ≤ 29a²` on `[−a, a]⁵`. -/
lemma six_sumsq_sub_sq_le {a d1 d2 d3 d4 d5 : ℝ} (ha : 0 ≤ a) (h1 : |d1| ≤ a) (h2 : |d2| ≤ a)
    (h3 : |d3| ≤ a) (h4 : |d4| ≤ a) (h5 : |d5| ≤ a) :
    6 * (d1^2+d2^2+d3^2+d4^2+d5^2) - (d1+d2+d3+d4+d5)^2 ≤ 29 * a^2 := by
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0
    simp only [abs_nonpos_iff] at h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5; norm_num
  have key := neg_two_pairs_le (d1/a) (d2/a) (d3/a) (d4/a) (d5/a)
  have b : ∀ d : ℝ, |d| ≤ a → 0 ≤ 1 + d / a ∧ 0 ≤ 1 - d / a := fun d hd => by
    rcases abs_le.mp hd with ⟨l, r⟩
    constructor
    · rw [← div_self hpos.ne', ← add_div]; exact div_nonneg (by linarith) hpos.le
    · rw [← div_self hpos.ne', ← sub_div]; exact div_nonneg (by linarith) hpos.le
  have k := key (b d1 h1).1 (b d1 h1).2 (b d2 h2).1 (b d2 h2).2 (b d3 h3).1 (b d3 h3).2 (b d4 h4).1
    (b d4 h4).2 (b d5 h5).1 (b d5 h5).2
  have hsq : ∀ d : ℝ, |d| ≤ a → d ^ 2 ≤ a ^ 2 := fun d hd => by
    have := abs_le_abs_of_nonneg (abs_nonneg d) hd
    nlinarith [sq_abs d, abs_nonneg d]
  have e : -2 * (d1/a*(d2/a)+d1/a*(d3/a)+d1/a*(d4/a)+d1/a*(d5/a)+d2/a*(d3/a)+d2/a*(d4/a)+d2/a*(d5/a)
      +d3/a*(d4/a)+d3/a*(d5/a)+d4/a*(d5/a)) =
      (-2 * (d1*d2+d1*d3+d1*d4+d1*d5+d2*d3+d2*d4+d2*d5+d3*d4+d3*d5+d4*d5)) / a ^ 2 := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at k
  nlinarith [hsq d1 h1, hsq d2 h2, hsq d3 h3, hsq d4 h4, hsq d5 h5]


/-- The common phase absorbs the mean of the five free coordinate offsets
and the fixed zero, giving the sharp centred cube radius. -/
theorem offset_in_label (c : Cluster) (hc : c.check = true) (aligned : sameCentre c = true)
    (code : Nat) (bin : code ∈ c.bins) (g : ℂ) (hg : ‖g‖ = 1)
    (v : Fin 6 → ℝ) (h0 : v 0 = 0)
    (box : ∀ i : Fin 5, |v i.succ - phase code i.succ| ≤ 1/192) :
    InPublishedLabel c.index (fun i => g * phasor (v i)) := by
  let d : Fin 6 → ℝ := fun i => v i - phase code i
  let μ := (∑ i, d i) / 6
  have dz : d 0 = 0 := by simp [d, h0, phase, digit]
  have acc := six_sumsq_sub_sq_le (by norm_num : (0:ℝ) ≤ 1/192)
    (box 0) (box 1) (box 2) (box 3) (box 4)
  change 6 * ((d 1)^2 + (d 2)^2 + (d 3)^2 + (d 4)^2 + (d 5)^2) -
    (d 1 + d 2 + d 3 + d 4 + d 5)^2 ≤ 29 * (1/192 : ℝ)^2 at acc
  have bound : (∑ i, (d i - μ)^2) ≤ (29/6 : ℝ)/192^2 := by
    dsimp only [μ]
    simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
    norm_num [dz]
    nlinarith only [acc]
  have sg : ‖g * phasor μ‖ = 1 := by
    rw [norm_mul, hg, one_mul]
    exact Complex.norm_exp_I_mul_ofReal _
  have member := retained_mem c hc aligned code bin (g * phasor μ) sg (fun i => d i - μ) bound
  convert member using 1
  funext i
  have split : v i = μ + (phase code i + (d i - μ)) := by dsimp [d]; ring
  rw [split, phasor_add, mul_assoc]

/-- Turn an exact five-digit match and the six coordinate values of a vector
into membership in the concrete continuous label. -/
theorem vector_of_matching_digits (c : Cluster) (hc : c.check = true) (aligned : sameCentre c = true)
    (b : Nat) (hb : b ∈ c.bins) (t : Fin 5 → Nat)
    (digits : ∀ i : Fin 5, digit b i.succ = ((2*t i+1 : Nat) : Int))
    (w : Fin 6 → ℂ) (hg : ‖w 0‖ = 1) (u : Fin 5 → ℝ)
    (cell : ∀ i : Fin 5, |u i - (2*(t i : ℝ)+1)/(2*96)| ≤ 1/(2*96))
    (coords : ∀ i : Fin 5, w i.succ = w 0 * phasor (u i)) :
    InPublishedLabel c.index w := by
  let v : Fin 6 → ℝ := Fin.cases (0 : ℝ) u
  have box (i : Fin 5) : |v i.succ - phase b i.succ| ≤ 1/192 := by
    have pm : phase b i.succ = (2*(t i : ℝ)+1)/(2*96) := by
      rw [phase, digits i]
      push_cast
      ring
    rw [show v i.succ = u i from rfl, pm]
    exact (cell i).trans (by norm_num)
  have mem := offset_in_label c hc aligned b hb (w 0) hg v rfl box
  convert mem using 1
  funext i
  refine Fin.cases ?_ (fun k => coords k) i
  have pzero : phasor 0 = 1 := by simpa using phasor_int (0 : ℤ)
  simp [v, pzero]

#print axioms offset_in_label
run_cmd
  for ax in (← Lean.collectAxioms ``vector_of_matching_digits) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the terminal cube radius: {ax}"

end QatlibOpenQuestions.MUB6.TaoTerminalBox
