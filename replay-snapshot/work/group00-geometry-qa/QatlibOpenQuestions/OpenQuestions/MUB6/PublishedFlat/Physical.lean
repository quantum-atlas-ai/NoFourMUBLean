module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedFlat.Defects
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalGerm
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSpecifiedSides
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All nine forced entries are flat on the actual first seed germ

The horizontal and vertical six-equation systems at each parameter imply the exact moments of the four supplied rows. The fixed sign choices select conjugate roots of the same quadratic. The released defect circuit therefore applies to exactly those rows and to their forced lower block.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

section

open Matrix ComplexConjugate
namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Physical
open Model L1 L1.FlatCircuits PublishedSide
theorem jS_eq (s t r : ℂ) : jS s t r = gJ s t r := by
  simp only [jS, gJ]
  rw [← Complex.conj_re]; simp [map_mul]

theorem etaS_eq (s t r : ℂ) : etaS s t r = gEta s t r := by
  simp only [etaS, gEta, pS, gPs, gX, jS_eq]

theorem chiS_eq (s t r : ℂ) : chiS s t r = gChi s t r := by
  simp only [chiS, gChi, pS, gPs, gX, jS_eq]


private theorem rs_eq (s t r : ℂ) : RS s t r = gR s t r := by
  simp only [RS,gR,gS_eq,etaS_eq,chiS_eq]

theorem forced_flat_of_rows (ρ : Fin 4 → ℂ) (hu : ∀ i, Complex.normSq (ρ i)=1)
    (x y x' y' : Fin 3 → ℂ)
    (hx : ∀ j, Complex.normSq (x j) = 1) (hy : ∀ j, Complex.normSq (y j) = 1)
    (hx' : ∀ j, Complex.normSq (x' j) = 1) (hy' : ∀ j, Complex.normSq (y' j) = 1)
    (hs : sS x = sh ρ) (ht : sS y = th ρ) (hr : rS x y = rh ρ)
    (hs' : sS x' = sv ρ) (ht' : sS y' = tv ρ) (hr' : rS x' y' = rv ρ)
    (horizontal : (TS x y).im < 0) (vertical : 0 < (TS x' y').im)
    (db : IsUnit (sideMat x y).det) (dc : IsUnit (sideMat x' y')ᵀ.det) :
    EntrywiseUnit (ForcedCompletion.forced (sideMat x y) (sideMat x' y')ᵀ (Em ρ)) := by
  have hne : hS x y ≠ 0 := by
    intro h
    have : (TS x y).im = 0 := by simp [TS,h]
    exact (ne_of_lt horizontal) this
  have vne : hS x' y' ≠ 0 := by
    intro h
    have : (TS x' y').im = 0 := by simp [TS,h]
    exact (ne_of_gt vertical) this
  have rs := RS_eq_im_sq hx hy hne
  simp only [hs,ht,hr,rs_eq] at rs
  have strict : Strict ρ := ⟨hu,by
    rw [rs]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero (ne_of_lt horizontal))⟩
  obtain ⟨h1,h2⟩ := TS_root hx hy hne
  obtain ⟨v1,v2⟩ := TS_root hx' hy' vne
  obtain ⟨eg,ee,ec⟩ := hv_eq hu
  simp only [hs,ht,hr,gS_eq,etaS_eq,chiS_eq] at h1 h2
  simp only [hs',ht',hr',gS_eq,etaS_eq,chiS_eq] at v1 v2
  change gG (sv (ρ)) (tv (ρ)) (rv (ρ)) = _ at eg
  change gEta (sv (ρ)) (tv (ρ)) (rv (ρ)) = _ at ee
  change gChi (sv (ρ)) (tv (ρ)) (rv (ρ)) = _ at ec
  rw [eg,ee] at v1
  rw [ec] at v2
  have hc : TS x' y' = conj (TS x y) := by
    rcases eq_or_eq_conj_of_roots v1 v2 h1 h2 with same | opposite
    · rw [same] at vertical; linarith
    · exact opposite
  have eu : EntrywiseUnit (Em ρ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Em,Model.corner,hu]
  have w := W_zero strict F_valid hx hy hx' hy' hs ht hr hs' ht' hr' rfl hc h1 h2 db
  have z := (flat_of_W (Em ρ) (sideMat x y) (sideMat x' y')ᵀ eu
    (horiz_cand strict hx hy hs ht hr) (vert_cand strict hx' hy' hs' ht' hr') db dc w).1
  simpa only [forcedD_eq] using z

open QatlibOpenQuestions.MUB6.SeedSide
open SpecifiedSides SideGram Orientation Neighborhood
open SideGerm (Parameter)

theorem source_corner (t : Parameter) : Em (params t) = SideGram.E t := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Em,Model.corner,SideGram.E,phaseMatrix,seedPhases,params,cis]

theorem source_side (h : Space) : L1.sideMat (firstRow h) (secondRow h)=SideGram.B h := (SpecifiedSides.actual_sideMat h).symm

theorem forced_flat_of_sides (t : Parameter) (h v : Space)
    (he : equations t h=0) (ve : equations (transposeSeed t) v=0)
    (hb : 0<(signature (SideGram.B h)).im) (vc : (signature (SideGram.B v)).im<0)
    (db : (SideGram.B h).det ≠ 0) (dc : (SideGram.C v).det ≠ 0) :
    ∀ i j, Complex.normSq (ForcedCompletion.forced (SideGram.B h) (SideGram.C v) (SideGram.E t) i j)=1 := by
  have hm := matches_of_zero he
  have vm := matches_of_zero ve
  have hu (i) : Complex.normSq (params t i)=1 := by simp [params,cis,Complex.normSq_eq_norm_sq]
  have dh : IsUnit (L1.sideMat (firstRow h) (secondRow h)).det := by
    rw [source_side]; exact isUnit_iff_ne_zero.mpr db
  have dv : IsUnit (L1.sideMat (firstRow v) (secondRow v))ᵀ.det := by
    rw [source_side]; exact isUnit_iff_ne_zero.mpr dc
  have hn : (TS (firstRow h) (secondRow h)).im<0 := by
    change (sideT (firstRow h) (secondRow h)).im<0
    rw [sideT_im]; exact neg_neg_of_pos hb
  have vp : 0<(TS (firstRow v) (secondRow v)).im := by
    change 0<(sideT (firstRow v) (secondRow v)).im
    rw [sideT_im]; exact neg_pos.mpr vc
  have f := forced_flat_of_rows (params t) hu _ _ _ _ (rows_unit h).1 (rows_unit h).2
    (rows_unit v).1 (rows_unit v).2 hm.1 hm.2.1 hm.2.2 vm.1 vm.2.1 vm.2.2 hn vp dh dv
  rw [source_corner,source_side,source_side] at f
  exact f

theorem all_entries (t : Parameter) (h v : Space)
    (hd : ∀ i j, Complex.normSq (ForcedCompletion.forced (SideGram.B h) (SideGram.C v) (SideGram.E t) i j)=1) :
    let m := ForcedCompletion.Seed0.joinBlocks (SideGram.E t) (SideGram.B h) (SideGram.C v) (ForcedCompletion.forced (SideGram.B h) (SideGram.C v) (SideGram.E t))
    ∀ i j, ‖m i j‖=1 := by
  intro H i j
  have nm {z : ℂ} (h : Complex.normSq z=1) : ‖z‖=1 := by
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg z]
  apply nm
  dsimp only [H,ForcedCompletion.Seed0.joinBlocks,Matrix.submatrix_apply]
  cases a : ForcedCompletion.Seed0.splitIndices i with
  | inl i => cases b : ForcedCompletion.Seed0.splitIndices j with
    | inl j => exact seed_entries_unit t i j
    | inr j => exact side_entries_unit h i j
  | inr i => cases b : ForcedCompletion.Seed0.splitIndices j with
    | inl j => exact side_entries_unit v j i
    | inr j => exact hd i j

open Filter Metric
open scoped Topology

theorem prescribed_center_flat :
    ∃ h v : Space,
      h∈closedBall (rationalPoint Center.Seed0.horizontalCenter) Center.Seed0.horizontal.ε ∧
      v∈closedBall (rationalPoint Center.Seed0.verticalCenter) Center.Seed0.vertical.ε ∧
      equations SideGerm.sourceTheta h=0 ∧
      equations (transposeSeed SideGerm.sourceTheta) v=0 ∧
      (∀ i j, ‖ForcedCompletion.Seed0.actualH h v i j‖=1) := by
  obtain ⟨⟨h,⟨hh,he,db,hb⟩,_⟩,⟨v,⟨hv,ve,_,vc⟩,_⟩⟩ := Orientation.Seed0.oriented_center_roots
  have ev : equations (transposeSeed SideGerm.sourceTheta) v=0 := by rw [SideGerm.transposes_at_center]; exact ve
  have dc := Orientation.Seed0.vertical_completion_block_nonsingular _ hv
  exact ⟨h,v,hh,hv,he,ev,all_entries SideGerm.sourceTheta h v
    (forced_flat_of_sides SideGerm.sourceTheta h v he ev hb vc db dc)⟩

theorem actual_local_flat_germ :
    ∃ h v : Parameter→Space, AnalyticAt ℝ h SideGerm.sourceTheta ∧ AnalyticAt ℝ v SideGerm.sourceTheta ∧
      h SideGerm.sourceTheta ∈ closedBall (rationalPoint Center.Seed0.horizontalCenter) Center.Seed0.horizontal.ε ∧
      v SideGerm.sourceTheta ∈ closedBall (rationalPoint Center.Seed0.verticalCenter) Center.Seed0.vertical.ε ∧
      ∀ᶠ θ in 𝓝 SideGerm.sourceTheta,
        let m := ForcedCompletion.Seed0.joinBlocks (SideGram.E θ) (SideGram.B (h θ)) (SideGram.C (v θ))
          (ForcedCompletion.forced (SideGram.B (h θ)) (SideGram.C (v θ)) (SideGram.E θ))
        (∀ i j, ‖m i j‖ = 1) ∧ m*mᴴ = (6:ℂ) • 1 := by
  obtain ⟨h,v,ha,va,h0,v0,roots⟩ := SideGerm.first_local_branches_anchored
  refine ⟨h,v,ha,va,h0,v0,?_⟩
  filter_upwards [roots] with θ row
  obtain ⟨he,ve,db,dc,hb,vc,gram⟩ := row
  exact ⟨all_entries θ (h θ) (v θ) (forced_flat_of_sides θ (h θ) (v θ) he ve hb vc db dc),gram.1⟩

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Physical

end
