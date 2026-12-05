import KernelAtlas.X.SC175.UpperPairs.PairSymmetry
import KernelAtlas.X.SC175.UpperPairs.Decision
import KernelAtlas.Joint2S

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

noncomputable def stage_from_ordered {tb : Tab} {c : Cfg} {pq : ParQ} {t : T2Cfg} {tq : TParQ} {L1 L2 L3 L4 L5 : List CT}
    {rH n r rF : ℝ} {labs : List Lab} {oR uR : ℕ → ℕ}
    (hcov : ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat tb.pq) (Tmat t.tc tq) rH n r rF c.W0 (leafL labs) β)
    (hp : ParOK c pq) (ht : T2ParOK c pq t tq) (htab : tabB tb c pq L1 L2 L3 L4 L5 = true)
    (hok : labsOK labs = true) (hsm : labsSmall labs = true) (hed : ∀ b d : Fin labs.length, b ≤ d → ∃ o u : Nat,
        decision tb c pq t tq labs oR uR b d o u = true)
    (hgr : NoTwoCliques (fun b d : Fin labs.length => (oR b).testBit d = true)
      (fun b d : Fin labs.length => (uR b).testBit d = true))
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ z, cnorm (Qop ((1 / (2 * Real.pi)) • Pmat tb.pq) z) ≤ K * cnorm z)
    (hKb : K ≤ pq.Kbar) (hr : r ≤ pq.rbar) (hrF : rF ≤ pq.rFbar) (hrH : rH ≤ tq.rHbar) (hn : n ≤ tq.nbar) :
    StageCCert ((1 / (2 * Real.pi)) • Pmat tb.pq) (Tmat t.tc tq) rH n r rF :=
  have hEU : euB tb = true := tabB_euB htab
  have pairs (δ : RMat6) (hδ : Admissible (Tmat t.tc tq) rH n r rF δ)
      (b d : Fin labs.length) :
      ((oR b).testBit d = true ∨ EdgeOExcl ((1/(2*Real.pi)) • Pmat tb.pq) δ
        (labs.get b).v (labs.get b).s (labs.get d).v (labs.get d).s) ∧
      ((uR b).testBit d = true ∨ EdgeUExcl ((1/(2*Real.pi)) • Pmat tb.pq) δ
        (labs.get b).v (labs.get b).s (labs.get d).v (labs.get d).s) := by
    apply OrderedPairs.directions (v := fun i : Fin labs.length => (labs.get i).v)
      (s := fun i => (labs.get i).s) (O := fun i j => (oR i).testBit j = true)
      (U := fun i j => (uR i).testBit j = true)
    intro i j hij
    obtain ⟨o,u,ok⟩ := hed i j hij
    simp only [decision, Bool.and_eq_true, Bool.or_eq_true, getD_fin] at ok
    constructor
    · rcases ok.1 with (keep | direct) | joint
      · exact Or.inl keep
      · exact Or.inr (edgeOB_sound hp hEU (labsOK_spec hok (List.get_mem _ _)) direct _ δ)
      · exact Or.inr (jointOB_sound hp ht htab (labsOK_spec hok (List.get_mem _ _)) joint
          hK0 hK hKb hr hrF hrH hn δ hδ)
    · rcases ok.2 with (keep | direct) | joint
      · exact Or.inl keep
      · exact Or.inr (edgeUB_sound hp hEU (labsOK_spec hok (List.get_mem _ _)) direct _ δ)
      · exact Or.inr (jointUB_sound hp ht htab (labsOK_spec hok (List.get_mem _ _)) joint
          hK0 hK hKb hr hrF hrH hn δ hδ)
  { ι := {l : (I6 → ℝ) × ℝ // l.1 j0 = 0 ∧ 0 ≤ l.2 ∧
      ((∀ δ, Admissible (Tmat t.tc tq) rH n r rF δ → LeafRej ((1 / (2 * Real.pi)) • Pmat tb.pq) δ l.1 l.2) ∨
        ∃ L ∈ labs, ∀ x : I6 → ℝ, ∑ j, x j = 0 → ∑ j, x j ^ 2 ≤ 29 / 6 * l.2 ^ 2 →
          InLabel L.v L.s (fun j => e (l.1 j + x j)))}
    α := Fin labs.length
    u := fun l => l.1.1
    a := fun l => l.1.2
    v := fun b => (labs.get b).v
    s := fun b => (labs.get b).s
    O := fun b d => (oR b).testBit d = true
    U := fun b d => (uR b).testBit d = true
    hu0 := fun l => l.2.1
    htree := fun β hβ0 hβ => by
      obtain ⟨u, a, hu0, ha0, hin, hcase⟩ := hcov β hβ0 hβ
      refine ⟨⟨(u, a), hu0, ha0, ?_⟩, ha0, hin⟩
      rcases hcase with hrej | ⟨t1, t2, t3, t4, t5, rfl, rfl, hl⟩
      · exact .inl hrej
      · obtain ⟨L, hL, hx⟩ := leafL_sound hok hl
        exact .inr ⟨L, hL, fun x hx0 hx2 => hx x hx0 hx2⟩
    hleaf := fun l => by
      rcases l.2.2.2 with hrej | ⟨L, hL, hx⟩
      · exact .inl hrej
      · obtain ⟨i, rfl⟩ := List.get_of_mem hL
        exact .inr ⟨i, hx⟩
    hsmall := fun b => labsSmall_spec hsm (List.get_mem _ _)
    hO := fun b d miss δ hδ => ((pairs δ hδ b d).1).resolve_left miss
    hU := fun b d miss δ hδ => ((pairs δ hδ b d).2).resolve_left miss
    hgraph := hgr }

#print axioms stage_from_ordered
run_cmd do
  for ax in ← Lean.collectAxioms ``stage_from_ordered do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
