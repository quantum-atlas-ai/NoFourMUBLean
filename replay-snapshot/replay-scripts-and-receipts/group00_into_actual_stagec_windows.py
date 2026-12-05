"""Use the analytic part of Return X to place a real Group00 Hadamard in the certified SC175 bins."""
from continue_proofs_dec03 import t,w,build,done
from pathlib import Path
import subprocess,time
up=w/'.lake/mub6-upstream';g=up/'kernel_atlas/lean/KernelAtlas';q=t/'group00-actual-stagec-windows';q.mkdir(exist_ok=True)
joint=w/'.lake/mub6-joint/work/package'
def store(name,text,dest):
    for f in (q/(name+'.lean'),dest/(name+'.lean')):
        f.parent.mkdir(parents=True,exist_ok=True)
        if f.exists():assert f.read_text()==text
        else:f.write_text(text)
def audit(name):
    return '#print axioms '+name+'\nrun_cmd do\n  for ax in ← Lean.collectAxioms ``'+name+' do\n    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"\n'
def pinned(rel):
    src=(up/rel).read_text()
    orig=subprocess.check_output(['git','-C',t.parent/'mub6-intake-20261201/no-four','show','827b48379bf52fc0272654afe54f682f7eb77036:'+rel],text=True)
    assert src==orig,rel
    return src
main=pinned('lean/NoFourMUBs/X/Main.lean')
s=main[main.index('theorem exclude_of_cert'):main.index('  rw [phaseMat_eq_E, smul_add] at hq\'')].replace('theorem exclude_of_cert','theorem admissible_displacement')
a=s.index('    (C : StageCCert');b=s.index('    (hσ0',a);s=s[:a]+s[b:]
s=s.replace('    ¬ QuartetEdge (phaseMat (PF + δ)) := by\n  intro hq','''    let Δ := (1/(2*Real.pi)) • hor (PF + δ - P)
    Equivalent (phaseMat (PF + δ)) (E ((1/(2*Real.pi)) • P + Δ)) ∧
      Admissible V (rH/(2*Real.pi)) (n/(2*Real.pi)) (rcol/(2*Real.pi)) (rF/(2*Real.pi)) Δ := by''')
s='\n'.join(ln for ln in s.splitlines() if not ln.startswith("  have hq'"))+'''
  have same : phaseMat (P+δ') = E (c • P + c • δ') := by rw [phaseMat_eq_E,smul_add]
  exact ⟨same ▸ equivalent_symm heq,hadm⟩
'''
s='''import NoFourMUBs.X.Main
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace NoFourMUBs.X
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC

/-- Horizontal Hadamard perturbations have a representative satisfying all four Stage C radius bounds. -/
'''+s+'\n'+audit('admissible_displacement')+'end NoFourMUBs.X\n'
store('SlabDisplacement',s,up/'lean/NoFourMUBs/X')
xc=pinned('kernel_atlas/lean/KernelAtlas/X/SC175/XC.lean')
stage=pinned('kernel_atlas/lean/KernelAtlas/X/StageC.lean')
setup=stage[stage.index('  simp only [xB,'):stage.index('  have hpq : tbN.pq')]
scalar=stage[stage.index('  have hs2 := sqrt2_le_s2hi'):stage.index('\nend NoFourMUBs.KernelAtlas.X')]
scalar=scalar.replace('  refine exclude_of_cert','  refine admissible_displacement').replace('(fun w => ?_) C (by exact_mod_cast hσ0)','(fun w => ?_) (by exact_mod_cast hσ0)')
s='''import NoFourMUBs.X.SlabDisplacement
import KernelAtlas.X.StageC
import KernelAtlas.X.SC175.Sigma
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.PilotPlacement
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.SeedAtlas NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X NoFourMUBs.X

'''+xc[xc.index('noncomputable def rads'):xc.index('/-- **Return X')]+'''/-- Transfer the exact Return X center and its original numeric bounds to an actual admissible displacement. -/
private theorem place_from_checks {tb tbN : Tab} {tc : TCfg} {tq : TParQ} {pq : ParQ} {R : XRadii} {ρ σ e0 j1 : ℚ} {S : SigQ}
    (hx : xB tb tc tq pq R ρ σ e0 j1 = true) (hN : tbN.PqL = tb.PqL)
    (hS : sigmaOK tbN (frameOf tc tq) S σ = true) (he : e0OK tbN e0 = true) (hj : j1OK tbN (frameOf tc tq) j1 = true)
    {δ : RMat6} (hδ : IsHorizontal δ) (hδρ : frob δ ≤ ρ) (hH : Hadamard6.IsHadamard (phaseMat (PF + δ))) :
    ∃ Δ : RMat6, Equivalent (phaseMat (PF+δ)) (E ((1/(2*Real.pi)) • Pmat tb.pq + Δ)) ∧
      Admissible (Tmat tc tq) tq.rHbar tq.nbar pq.rbar pq.rFbar Δ := by
'''+setup+'''  let Δ := (1/(2*Real.pi)) • hor (PF+δ-Ptil)
  have placed : Equivalent (phaseMat (PF+δ)) (E ((1/(2*Real.pi)) • Ptil + Δ)) ∧
      Admissible V ((R.rH:ℝ)/(2*Real.pi)) ((R.n:ℝ)/(2*Real.pi)) ((R.rcol:ℝ)/(2*Real.pi)) ((R.rF:ℝ)/(2*Real.pi)) Δ := by
'''+''.join('  '+ln+'\n' for ln in scalar.splitlines())+'''  rw [hP,hT]
  obtain ⟨equiv, ⟨η,ν,eqn,hw,hν⟩,hcols,hfrob⟩ := placed
  exact ⟨Δ,equiv,⟨η,ν,eqn,hw.trans (le_barQ hrH0 hrH),hν.trans (le_barQ hn0 hn)⟩,
    fun k => (hcols k).trans (le_barQ hrc0 hr), hfrob.trans (le_barQ hrF0 hrF)⟩

/-- The original SC175 center and parameters apply to every Hadamard displacement in the Fourier radius 7/40. -/
theorem at_radius {δ : RMat6} (horδ : IsHorizontal δ) (near : frob δ ≤ 7/40)
    (had : Hadamard6.IsHadamard (phaseMat (PF+δ))) :
    ∃ Δ : RMat6, Equivalent (phaseMat (PF+δ)) (E ((1/(2*Real.pi)) • Pmat tab.pq + Δ)) ∧
      Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar Δ :=
  place_from_checks (tbN := tabN) hx rfl sigmaOK_ e0OK_ j1OK_ horδ
    (near.trans (by norm_num [rhoq] : (7/40:ℝ) ≤ (rhoq:ℝ))) had

'''+audit('at_radius')+'end NoFourMUBs.KernelAtlas.X.SC175.PilotPlacement\n'
# Moving the analytic argument out of the implication discards the original generator's trailing blank line.
s='\n'.join(line.rstrip() for line in s.splitlines())+'\n'
store('PilotPlacement',s,g/'X/SC175')
s='''import MUB6Joint.Mixed.FourierGroup00Bounds
import KernelAtlas.X.SC175.PilotPlacement
import KernelAtlas.X.SC175.PilotSlabBars
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Place a genuine Hadamard from each of the four source enclosures in the published SC175 admissible set. -/
theorem group00_admissible (i : Fin 4) :
    let s := (Group00.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ),
      wnorm w ≤ (s.radius:ℝ) → frob (Q-center s-tang (dirs s) w-wind N) ≤ (s.normal:ℝ) →
      Hadamard6.IsHadamard (phaseMat Q) →
      ∃ Δ : RMat6, Equivalent (phaseMat Q) (E ((1/(2*Real.pi)) • Pmat tab.pq + Δ)) ∧
        Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar Δ := by
  dsimp only
  intro Q N w hw hn had
  obtain ⟨Z,M,link,near⟩ := group00_near i Q N w hw hn
  have windEq := NoFourMUBs.X.equivalent_wind Z M
  obtain ⟨Δ,placed,ad⟩ := PilotPlacement.at_radius (hor_isHorizontal _) near
    (isHadamard_of_equivalent (equivalent_symm windEq) (isHadamard_of_equivalent link had))
  exact ⟨Δ,equivalent_trans (equivalent_trans link (equivalent_symm windEq)) placed,ad⟩

/-- A point of a certified root window is rejected for the actual perturbation, or lies in a bin carried by an original label. -/
def RayClassified (Δ : RMat6) (β : I6 → ℝ) : Prop :=
  ∃ (u : I6 → ℝ) (a : ℝ), u j0 = 0 ∧ 0 ≤ a ∧ (∀ j, |β j-u j| ≤ a) ∧
    (LeafRej ((1/(2*Real.pi)) • Pmat tab.pq) Δ u a ∨ ∃ L ∈ labs2,
      ∀ x : I6 → ℝ, ∑ j, x j = 0 → ∑ j, x j^2 ≤ 29/6*a^2 → InLabel L.v L.s (fun j => e (u j+x j)))

/-- On four certified phase windows classify rays against a representative of the very same input Hadamard. -/
theorem group00_windows (i : Fin 4) :
    let s := (Group00.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ),
      wnorm w ≤ (s.radius:ℝ) → frob (Q-center s-tang (dirs s) w-wind N) ≤ (s.normal:ℝ) →
      Hadamard6.IsHadamard (phaseMat Q) →
      ∃ Δ : RMat6, Equivalent (phaseMat Q) (E ((1/(2*Real.pi)) • Pmat tab.pq + Δ)) ∧
        ∀ (k : Fin 4) (β : I6 → ℝ), β j0 = 0 → |β m1-T1_0.k/192| ≤ 2^3/192 →
          |β m2-(PilotSlabs.second k).k/192| ≤ 2^3/192 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) → RayClassified Δ β := by
  dsimp only
  intro Q N w hw hn had
  obtain ⟨Δ,eqv,ad⟩ := group00_admissible i Q N w hw hn had
  refine ⟨Δ,eqv,?_⟩
  intro k β zero one two cube
  obtain ⟨u,a,hu,ha,hit,choice⟩ := PilotSlabs.covered_at_bars k β zero one two cube
  refine ⟨u,a,hu,ha,hit,?_⟩
  rcases choice with rej | ⟨t1,t2,t3,t4,t5,rfl,rfl,leaf⟩
  · exact Or.inl (rej Δ ad)
  · obtain ⟨lab,mem,hx⟩ := leafL_sound labs2OK leaf
    exact Or.inr ⟨lab,mem,fun x z b => hx x z b⟩
'''
s+='\n'+audit('group00_admissible')+'\n'+audit('group00_windows')+'end MUB6Joint.MixedFourier\n'
store('Group00Windows',s,joint/'MUB6Joint/Mixed')
build('stagec-hadamard-displacement',up,['NoFourMUBs.X.SlabDisplacement'],10)
build('stagec-original-phase-admissibility',up,['KernelAtlas.X.SC175.PilotPlacement'],10)
while not done('four-original-sc175-at-published-radii'):time.sleep(15)
build('fourier-group00-to-actual-stagec-windows',joint,['MUB6Joint.Mixed.Group00Windows'],10)
