import MUB6Joint.NormalPathBinding
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSharpNormalRate
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
open Matrix Set
namespace QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference.Ray
open StoredJacobian GramVariation PhysicalNormalMap PublishedProjection ProjectedGram
open ProjectedPredictor (Normal projected projected_deriv)
open DirectDifference

noncomputable def jacApply (w : Matrix (Fin 21) (Fin 30) ℝ) (z : P→Fin 6→ℂ)
    (u : Fin 4→Phase) (h : Fin 4→Fin 4→Phase) (d : Fin 21→Phase)
    (p : Parameters) (y v : Normal) : Normal :=
  (fderiv ℝ (equation w z (rawSlopes u) (rawCurvatures h) (rawNormals d)) (p,y) ∘L
    ContinuousLinearMap.inr ℝ Parameters Normal) v

noncomputable def paramCurve (w : Matrix (Fin 21) (Fin 30) ℝ) (z : P→Fin 6→ℂ)
    (u : Fin 4→Phase) (h : Fin 4→Fin 4→Phase) (d : Fin 21→Phase)
    (p : Parameters) (v : Normal) (n : Fin 6) (t : ℝ) : Normal :=
  projected w (weights z d v) (velocity (rawSlopes u) (fun j=>p j))
    (acceleration (rawCurvatures h) (fun j=>p j)) n t

noncomputable def normalCurve (w : Matrix (Fin 21) (Fin 30) ℝ) (z : P→Fin 6→ℂ)
    (u : Fin 4→Phase) (h : Fin 4→Fin 4→Phase) (d : Fin 21→Phase)
    (p : Parameters) (v q : Normal) (n : Fin 6) (t : ℝ) : Normal :=
  projected w (shiftedWeights z u h d p v) (normalSpeed d q) (fun _ _=>0) n t

/-- Real physical directional derivative bound obtained by the two original
paths. The five finite norm assumptions are explicit, not hidden. -/
theorem sharp_applied_bound (w : Matrix (Fin 21) (Fin 30) ℝ) (z : P→Fin 6→ℂ)
    (u : Fin 4→Phase) (h : Fin 4→Fin 4→Phase) (d : Fin 21→Phase)
    (p : Parameters) (v q : Normal) (r τ c a l b L x base : ℝ)
    (hr : 0≤r) (ht : 0≤τ)
    (p1 : ‖paramCurve w z u h d p v 1 0‖≤c)
    (p2 : ‖paramCurve w z u h d p v 2 0‖≤a)
    (p3 : ∀ t∈Icc 0 r, ‖paramCurve w z u h d p v 3 t‖≤l)
    (n1 : ‖normalCurve w z u h d (r•p) v q 1 0‖≤b+L*x^2*base)
    (n2 : ∀ t∈Icc 0 τ, ‖normalCurve w z u h d (r•p) v q 2 t‖≤L*x^3) :
    ‖jacApply w z u h d (r•p) (τ•q) v-jacApply w z u h d 0 0 v‖≤
      c*r+a*r^2/2+l*r^3/6+(b+L*x^2*base)*τ+L*x^3*τ^2/2 := by
  let f := paramCurve w z u h d p v
  let g := normalCurve w z u h d (r•p) v q
  let F : Fin 4→ℝ→Normal := ![fun t=>f 0 t-f 0 0,f 1,f 2,f 3]
  let G : Fin 3→ℝ→Normal := ![fun t=>g 0 t-g 0 0,g 1,g 2]
  have dF (i : Fin 3) (t : ℝ) (_ : t∈Icc 0 r) :
      HasDerivAt (F i.castSucc) (F i.succ t) t := by
    fin_cases i
    · simpa [F,f,paramCurve] using
        ((projected_deriv w (weights z d v) (velocity (rawSlopes u) (fun j=>p j))
          (acceleration (rawCurvatures h) (fun j=>p j)) 0 t).sub_const (f 0 0))
    · exact projected_deriv _ _ _ _ 1 t
    · exact projected_deriv _ _ _ _ 2 t
  have dG (i : Fin 2) (t : ℝ) (_ : t∈Icc 0 τ) :
      HasDerivAt (G i.castSucc) (G i.succ t) t := by
    fin_cases i
    · simpa [G,g,normalCurve] using
        ((projected_deriv w (shiftedWeights z u h d (r•p) v) (normalSpeed d q)
          (fun _ _=>0) 0 t).sub_const (g 0 0))
    · exact projected_deriv _ _ _ _ 1 t
  have bound := SharpNormalRate.sharp_split F G r τ c a l b L x base hr ht dF dG
      (by simp [F]) p1 p2 p3 (by simp [G]) n1 n2
  have ep : f 0 r=jacApply w z u h d (r•p) 0 v := (applied_ray w z u h d p v r).symm
  have e0 : f 0 0=jacApply w z u h d 0 0 v := by
    simpa only [f,paramCurve,jacApply,zero_smul] using (applied_ray w z u h d p v 0).symm
  have gn : g 0 τ=jacApply w z u h d (r•p) (τ•q) v :=
    (applied_normal_ray w z u h d (r•p) v q τ).symm
  have g0 : g 0 0=jacApply w z u h d (r•p) 0 v := by
    simpa only [g,normalCurve,jacApply,zero_smul] using (applied_normal_ray w z u h d (r•p) v q 0).symm
  have total : F 0 r+G 0 τ=jacApply w z u h d (r•p) (τ•q) v-jacApply w z u h d 0 0 v := by
    change (f 0 r-f 0 0)+(g 0 τ-g 0 0)=_
    rw [ep,e0,gn,g0]
    abel
  rw [total] at bound
  exact bound

#print axioms sharp_applied_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``sharp_applied_bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference.Ray
