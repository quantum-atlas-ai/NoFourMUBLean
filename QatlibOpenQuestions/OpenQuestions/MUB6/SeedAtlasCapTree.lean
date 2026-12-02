module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCapBounds
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCapCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A reflected dyadic partition check for spherical cap coverage
oq_supports: mub6

A box is homogeneous: multiplying every coordinate by the same positive
factor does not change its rays. Midpoint splits therefore require integers only.
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas

/-- Homogeneous integer endpoints of a four-coordinate box. -/
structure ZBox where
  lo : Fin 4 → ℤ
  hi : Fin 4 → ℤ

/-- One of the eight faces used to represent all rays. -/
def ZBox.face (axis : Fin 4) (pos : Bool) : ZBox :=
  let sign : ℤ := if pos then 1 else -1
  ⟨fun i => if i = axis then sign else -1, fun i => if i = axis then sign else 1⟩

/-- The two half-boxes, represented at twice the scale of their parent. -/
def ZBox.half (b : ZBox) (axis : Fin 4) (upper : Bool) : ZBox :=
  ⟨fun i => if i = axis ∧ upper = true then b.lo i + b.hi i else 2 * b.lo i,
   fun i => if i = axis ∧ upper = false then b.lo i + b.hi i else 2 * b.hi i⟩

/-- One corner of the box. Equal endpoints allow a fixed face coordinate. -/
def ZBox.vertex (b : ZBox) (bits : Fin 4 → Bool) (i : Fin 4) : ℤ :=
  if bits i then b.hi i else b.lo i

/-- Some positive scaling of the given point lies within the box. -/
def ZBox.HasRay (b : ZBox) (x : Fin 4 → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ i, (b.lo i : ℝ) ≤ t * x i ∧ t * x i ≤ (b.hi i : ℝ)

/-- The scalar product with a cap normal after clearing its rational denominator. -/
def Cap.integerDot (c : Cap) (v : Fin 4 → ℤ) : ℤ :=
  (c.den : ℤ) * (c.a * v 0 + c.b * v 1 + c.c * v 2 + c.d * v 3)

/-- A vertex test using integer order and multiplication only. -/
def Cap.testVertex (c : Cap) (v : Fin 4 → ℤ) : Bool :=
  let z := c.integerDot v
  decide (0 ≤ z ∧ c.num ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ≤ z ^ 2)

/-- The complete check of one leaf, including every corner and the sign of the cap height. -/
def Cap.testBox (c : Cap) (b : ZBox) : Bool :=
  decide (0 ≤ c.num ∧ ∀ a d e f : Bool, c.testVertex (b.vertex ![a,d,e,f]) = true)

/-- Leaves store published cap indices; splits halve one coordinate. -/
inductive CapTree where
  | leaf (id : Nat)
  | split (axis : Fin 4) (left right : CapTree)

/-- Check every leaf and both children of every split. -/
def CapTree.check (caps : Array Cap) : CapTree → ZBox → Bool
  | .leaf id, b => match caps[id]? with
    | some c => c.testBox b
    | none => false
  | .split i l r, b => l.check caps (b.half i false) && r.check caps (b.half i true)

/-- Coordinate embedding into the Euclidean norm used by phase spheres. -/
noncomputable def euclid : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap

private noncomputable def Cap.linear (c : Cap) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  (c.den : ℝ) • ((c.a : ℝ) • LinearMap.proj 0 + (c.b : ℝ) • LinearMap.proj 1 +
    (c.c : ℝ) • LinearMap.proj 2 + (c.d : ℝ) • LinearMap.proj 3)

private theorem linear_apply (c : Cap) (x : Fin 4 → ℝ) :
    c.linear x = (c.den : ℝ) * (c.a * x 0 + c.b * x 1 + c.c * x 2 + c.d * x 3) := rfl

private theorem norm_sq (x : Fin 4 → ℝ) :
    ‖euclid x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  simpa [Fin.sum_univ_succ, add_assoc, euclid] using EuclideanSpace.real_norm_sq_eq (euclid x)

private theorem vertex_sound (c : Cap) (v : Fin 4 → ℤ) (hv : c.testVertex v = true) :
    (c.num : ℝ) * ‖euclid (fun i => (v i : ℝ))‖ ≤ c.linear (fun i => (v i : ℝ)) := by
  simp only [Cap.testVertex, decide_eq_true_eq] at hv
  let x := fun i => (v i : ℝ)
  have he : (c.integerDot v : ℝ) = c.linear x := by
    simp [Cap.integerDot, linear_apply, x]
  have h0 : 0 ≤ c.linear x := he ▸ (by exact_mod_cast hv.1 : (0 : ℝ) ≤ (c.integerDot v : ℝ))
  have hsq : (c.num : ℝ) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ≤
      (c.integerDot v : ℝ) ^ 2 := by
    dsimp [x]
    exact_mod_cast hv.2
  rw [← norm_sq x, he, ← mul_pow] at hsq
  exact le_of_sq_le_sq hsq h0

private theorem box_sound (c : Cap) (b : ZBox) (hb : c.testBox b = true)
    (x : Fin 4 → ℝ) (hx : b.HasRay x) : c.Hits ‖euclid x‖ x := by
  simp only [Cap.testBox, decide_eq_true_eq] at hb
  obtain ⟨t, ht, htx⟩ := hx
  have hn : (0 : ℝ) ≤ c.num := by exact_mod_cast hb.1
  have hgeom := cap_on_box_of_vertices euclid c.linear hn
    (fun i => (b.lo i : ℝ)) (fun i => (b.hi i : ℝ))
  have hall : (c.num : ℝ) * ‖euclid (t • x)‖ ≤ c.linear (t • x) := by
    apply hgeom
    · intro z hz
      classical
      let bits : Fin 4 → Bool := fun i => decide (z i = (b.hi i : ℝ))
      have he : z = fun i => ((b.vertex bits i : ℤ) : ℝ) := by
        funext i
        by_cases hi : z i = (b.hi i : ℝ)
        · simp [bits, ZBox.vertex, hi]
        · simpa [bits, ZBox.vertex, hi] using (hz i).resolve_right hi
      rw [he]
      have hbv := hb.2 (bits 0) (bits 1) (bits 2) (bits 3)
      have hbits : ![bits 0, bits 1, bits 2, bits 3] = bits := by
        funext i
        fin_cases i <;> rfl
      rw [hbits] at hbv
      exact vertex_sound c _ hbv
    · exact htx
  simp only [LinearMap.map_smul, norm_smul, Real.norm_of_nonneg ht.le, smul_eq_mul] at hall
  change (c.num : ℝ) * ‖euclid x‖ ≤ c.linear x
  rwa [mul_left_comm, mul_le_mul_iff_right₀ ht] at hall

private theorem half_mem {b : ZBox} {x : Fin 4 → ℝ} (hx : b.HasRay x) (axis : Fin 4) :
    (b.half axis false).HasRay x ∨ (b.half axis true).HasRay x := by
  obtain ⟨t, ht, h⟩ := hx
  rcases le_total (2 * (t * x axis)) ((b.lo axis : ℝ) + b.hi axis) with hl | hr
  · left
    refine ⟨2*t, by positivity, fun i => ?_⟩
    by_cases hi : i = axis
    · subst i
      simp [ZBox.half]
      constructor <;> linarith [h axis]
    · simp [ZBox.half, hi]
      constructor <;> linarith [h i]
  · right
    refine ⟨2*t, by positivity, fun i => ?_⟩
    by_cases hi : i = axis
    · subst i
      simp [ZBox.half]
      constructor <;> linarith [h axis]
    · simp [ZBox.half, hi]
      constructor <;> linarith [h i]

/-- Any passing tree covers every real ray meeting its initial box. -/
theorem CapTree.sound {caps : Array Cap} (t : CapTree) {b : ZBox} (h : t.check caps b = true)
    (x : Fin 4 → ℝ) (hx : b.HasRay x) : ∃ c ∈ caps.toList, c.Hits ‖euclid x‖ x := by
  induction t generalizing b with
  | leaf id =>
    simp only [CapTree.check] at h
    split at h
    next c he => exact ⟨c, by simpa using Array.mem_of_getElem? he, box_sound _ _ h x hx⟩
    next => contradiction
  | split axis l r ihl ihr =>
    simp only [CapTree.check, Bool.and_eq_true] at h
    rcases half_mem hx axis with hl | hr
    · exact ihl h.1 hl
    · exact ihr h.2 hr

private theorem hitsSome_of_mem {r : ℝ} {x : Fin 4 → ℝ} {c : Cap} {cs : List Cap}
    (hm : c ∈ cs) (h : c.Hits r x) : HitsSome r x cs := by
  induction cs with
  | nil => simp at hm
  | cons a cs ih =>
    rcases List.mem_cons.mp hm with hca | hcs
    · exact Or.inl (hca ▸ h)
    · exact Or.inr (ih hcs)

/-- All rays through a box are contained in one of the concrete caps. -/
def BoxCovered (caps : Array Cap) (b : ZBox) : Prop :=
  ∀ x : Fin 4 → ℝ, b.HasRay x → ∃ c ∈ caps.toList, c.Hits ‖euclid x‖ x

/-- Compare the eight integer endpoints before accepting a separately generated subbox. -/
def ZBox.same (a b : ZBox) : Bool :=
  decide (∀ i, a.lo i = b.lo i ∧ a.hi i = b.hi i)

/-- Reconnect a shard whose published endpoint numerals agree with a computed subbox. -/
theorem BoxCovered.of_same {caps : Array Cap} {a b : ZBox} (hc : BoxCovered caps b)
    (he : a.same b = true) : BoxCovered caps a := by
  simp only [ZBox.same, decide_eq_true_eq] at he
  intro x hx
  obtain ⟨t, ht, hx⟩ := hx
  refine hc x ⟨t, ht, fun i => ?_⟩
  simpa only [(he i).1, (he i).2] using hx i

/-- Separately checked subboxes combine into a semantic certificate for the parent. -/
theorem boxCovered_split {caps : Array Cap} {b : ZBox} (i : Fin 4)
    (hl : BoxCovered caps (b.half i false)) (hr : BoxCovered caps (b.half i true)) :
    BoxCovered caps b := by
  intro x hx
  rcases half_mem hx i with left | right
  · exact hl x left
  · exact hr x right

/-- Semantic coverage of the eight cube faces implies the original sphere-cover condition. -/
theorem coversSphere_of_faces {caps : Array Cap}
    (h : ∀ axis pos, BoxCovered caps (ZBox.face axis pos)) :
    CoversSphere caps.toList := by
  intro r hr w hw
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 4 => |w i|)
    Finset.univ_nonempty
  have bounds (i : Fin 4) := abs_le.mp (hmax i (Finset.mem_univ i))
  have hp : 0 < |w k| := by
    by_contra! hn
    have hz (i : Fin 4) : w i = 0 := by linarith [bounds i, abs_nonneg (w k)]
    simp [hz] at hw
    nlinarith [sq_pos_of_pos hr]
  let pos := decide (0 ≤ w k)
  have face : (ZBox.face k pos).HasRay w := by
    refine ⟨|w k|⁻¹, inv_pos.mpr hp, fun i => ?_⟩
    by_cases hi : i = k
    · subst i
      by_cases hsign : 0 ≤ w k
      · have hpos : 0 < w k := by rwa [abs_of_nonneg hsign] at hp
        simp [ZBox.face, pos, hsign, abs_of_nonneg hsign, ne_of_gt hpos]
      · have hneg : w k < 0 := lt_of_not_ge hsign
        simp [ZBox.face, pos, hsign, abs_of_neg hneg, ne_of_lt hneg]
    · have h1 := (mul_le_mul_of_nonneg_left (bounds i).1 (inv_pos.mpr hp).le)
      have h2 := (mul_le_mul_of_nonneg_left (bounds i).2 (inv_pos.mpr hp).le)
      simp [ZBox.face, hi] at ⊢
      simpa [hp.ne'] using And.intro h1 h2
  obtain ⟨c, hc, hit⟩ := h k pos w face
  have hnorm : ‖euclid w‖ = r := by
    have hsq := norm_sq w
    nlinarith [norm_nonneg (euclid w)]
  exact hitsSome_of_mem hc (hnorm ▸ hit)

/-- Eight passing face trees supply exact continuous spherical coverage for the cap family. -/
theorem coversSphere_of_faceTrees {caps : Array Cap} (trees : Fin 4 → Bool → CapTree)
    (h : ∀ axis pos, (trees axis pos).check caps (ZBox.face axis pos) = true) :
    CoversSphere caps.toList :=
  coversSphere_of_faces (fun axis pos => (trees axis pos).sound (h axis pos))

end QatlibOpenQuestions.MUB6.SeedAtlas
