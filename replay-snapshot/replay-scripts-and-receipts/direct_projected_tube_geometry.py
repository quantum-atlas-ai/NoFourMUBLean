from continue_proofs_dec03 import w,t,build
from pathlib import Path
up=w/'.lake/mub6-upstream';kit=t/'fourier-tube-original-geometry';kit.mkdir(exist_ok=True)
def put(name,s,folder):
 for d in [kit,folder]:
  f=d/(name+'.lean')
  if f.is_file():assert f.read_text()==s
  else:f.write_text(s)
def audit(n):
 return f'#print axioms {n}\nrun_cmd do\n  for ax in ← Lean.collectAxioms ``{n} do\n    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"\n'
def generate():
 src=(t/'group00-actual-stagec-windows/SlabDisplacement.lean').read_text()
 s=src[:src.index('/-- Horizontal')] + """/-- Bounding the distance to any explicit Fourier tangent bounds the normal component in the original frame. -/
theorem tube_displacement {P : RMat6} {ρ ε n0 rH n rcol rF : ℝ}
    (hPF : frob (PF - P) ≤ ε) (hρ : 0 ≤ ρ) (hn : n0 + ε ≤ n)
    (hrH : ρ + ε ≤ rH) (hrF : ρ + ε ≤ rF)
    (hcol : (ρ + ε) ^ 2 ≤ 3 * (rcol - n) ^ 2) (hcn : n ≤ rcol)
    {δ : RMat6} (hδ : IsHorizontal δ) (hδρ : frob δ ≤ ρ)
    (hfit : ∃ a, frob (δ - tang V a) ≤ n0) :
"""
 s+=src[src.index('    let Δ :='):src.index('  have hH\'')]+src[src.index("  have hδ'h"):src.index('  have hνn')]
 s+="""  have hνn : frob ν ≤ n := by
    obtain ⟨a,ha⟩ := hfit
    have err : δ' - tang V a = (δ-tang V a) + hor (PF-P) := by
      have e : PF+δ-P = δ+(PF-P) := by abel
      rw [show δ' = hor (PF+δ-P) from rfl,e,hor_add,hor_eq_self hδ]
      abel
    have hb : frob (δ'-tang V a) ≤ n := by
      rw [err]
      exact (frob_add_le _ _).trans ((add_le_add ha ((frob_hor_le _).trans hPF)).trans hn)
    have ortho : ∑ i, ∑ j, (tang V w - tang V a) i j * ν i j = 0 := by
      simp only [Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib,inner_tang,hνT,mul_zero,Finset.sum_const_zero,sub_self]
    have split : δ' - tang V a = (tang V w - tang V a) + ν := by rw [hs]; abel
    refine (frob_le_of_sumsq_le ?_).trans hb
    rw [split,sumsq_add_of_orth ortho]
    linarith [sumsq_nonneg (tang V w - tang V a)]
"""
 s+=src[src.index('  have hcolδ'):src.index('#print axioms')]+audit('tube_displacement')+'end NoFourMUBs.X\n'
 put('SlabTube',s,up/'lean/NoFourMUBs/X')
 s="""import NoFourMUBs.X.SlabTube
import KernelAtlas.X.StageC
import KernelAtlas.X.SC175.T2Data
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 64000
namespace NoFourMUBs.KernelAtlas.X.SC175.DirectTube
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.SeedAtlas NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X NoFourMUBs.X

/-- Admissible perturbation at the published center from a distance 1/50 to its Fourier tangent plane (radians). -/
theorem at_tangent {δ : RMat6} (horizontal : IsHorizontal δ) (size : frob δ ≤ 7/40)
    (fit : ∃ a, frob (δ-tang V a) ≤ 1/50) :
    ∃ Δ : RMat6, Equivalent (phaseMat (PF+δ)) (E ((1/(2*Real.pi)) • Pmat tab.pq + Δ)) ∧
      Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar Δ := by
  have hp := Pmat_eq_Ptil (tb := tab) (by decide +kernel)
  have ht := Tmat_eq_V (tc := tcfg2) (tq := tq2) (by decide +kernel)
  rw [hp,ht]
  obtain ⟨equiv, ⟨η,ν,eqn,hw,hν⟩,hcols,hfrob⟩ := tube_displacement
    (n0 := 1/50) (n := ((2501/100000 : ℚ) : ℝ)) (rH := ((87501/500000 : ℚ) : ℝ)) (rF := ((87501/500000 : ℚ) : ℝ))
    (rcol := ((6303/50000 : ℚ) : ℝ)) frob_PF_sub_Ptil (by norm_num : (0:ℝ) ≤ 7/40)
    (by norm_num [epsX]) (by norm_num [epsX]) (by norm_num [epsX]) (by norm_num [epsX])
    (by norm_num) horizontal size fit
  have small (q b : ℚ) (pos : 0 ≤ q) (bd : q / (2*piLo) ≤ b) := le_barQ pos bd
  refine ⟨_,equiv,⟨η,ν,eqn,hw.trans ?_,hν.trans ?_⟩,fun j => (hcols j).trans ?_,hfrob.trans ?_⟩
  · exact small (87501/500000) tq2.rHbar (by decide +kernel) (by decide +kernel)
  · exact small (2501/100000) tq2.nbar (by decide +kernel) (by decide +kernel)
  · exact small (6303/50000) pq.rbar (by decide +kernel) (by decide +kernel)
  · exact small (87501/500000) pq.rFbar (by decide +kernel) (by decide +kernel)

"""+audit('at_tangent')+'end NoFourMUBs.KernelAtlas.X.SC175.DirectTube\n'
 put('DirectTube',s,up/'kernel_atlas/lean/KernelAtlas/X/SC175')
if __name__=='__main__':
 generate()
 build('fourier-fitting-in-original-frame',up,['NoFourMUBs.X.SlabTube'],10)
 build('fourier-fitting-at-released-bars',up,['KernelAtlas.X.SC175.DirectTube'],10)
