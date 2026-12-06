"""Generate exact target CW midpoints to avoid recomputing rational dot products
inside each of the 90 finite physical phasor checks. No Lean is invoked."""
import argparse,gzip,hashlib,json,re
from pathlib import Path

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read_matrix(p,name,m,n):
    body=p.read_text().split('def '+name+' :',1)[1].split(':=',1)[1].split('\ndef ',1)[0]
    ns=list(map(int,re.findall(r'-?\d+',body)));assert len(ns)==m*n,(p,name,len(ns))
    return [ns[i*n:(i+1)*n]for i in range(m)]
def lm(rows):return 'Matrix.of !['+','.join('!['+','.join(map(str,row))+']'for row in rows)+']'

def emit(b,out):
    plan=b/'seed3-weighted-physical-targets-plan.json.gz';x=json.load(gzip.open(plan,'rt'))
    wp=b/'seed3-fine-center-candidate/FineJacobian.lean';W=read_matrix(wp,'wNum',21,30)
    out.mkdir(parents=True,exist_ok=True);reg={}
    for g in x['groups']:
        i=g['group'];tag=f'G{i:02}';p=b/'seed3-weighted-targets-candidate/numeric'/(tag+'Readout.lean')
        C=read_matrix(p,'cNum',4,21);den=int(re.search(r'def cDen : ℤ := (\d+)',p.read_text())[1])
        assert C==g['C']['numerator'] and den==g['C']['denominator']
        CW=[[sum(C[i][k]*W[k][j] for k in range(21)) for j in range(30)] for i in range(4)]
        R=f'MUB6Joint.Seed3Weighted.{tag}'
        src=f'''import {R}.Readout
import MUB6Joint.WeightedAmplitudePhysical
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Matrix QatlibOpenQuestions.MUB6.SeedAtlas
open Orientation FineInterval
open ExactCenterGram.Seed3.Fine (wRef)
open SharpMonomialBoxes.Seed3 (order reRow imRow)
open SharpRawTensor.Seed3 (inputBox)
open WeightedAmplitudePhysical
namespace {R}
def cwNum : Matrix (Fin 4) (Fin 30) ℤ := {lm(CW)}
def cwDen : ℤ := cDen*(2:ℤ)^50
def exactMidpoint : Matrix (Fin 4) (Fin 30) ℚ := fun i j=>(cwNum i j:ℚ)/(cwDen:ℚ)
theorem midpoint_binding : ∀ i j,(cRef*wRef) i j=exactMidpoint i j := by
  intro i
  fin_cases i <;> decide +kernel
def fastWBox (i : Fin 4) (j : Fin 30) : RBall :=
  ⟨exactMidpoint i j,cFrob/10^9⟩
theorem fast_w_eq (i : Fin 4) (j : Fin 30) : fastWBox i j=targetBox cRef cFrob i j := by
  unfold fastWBox targetBox
  rw [midpoint_binding]
def fastAmpBox (n : Fin 90) (i : Fin 4) (j : Fin 2) : RBall :=
  let (p,k) := order.symm n
  let a := fastWBox i (reRow p)
  let b := fastWBox i (imRow p)
  let x := inputBox.zRe p k
  let y := inputBox.zIm p k
  if j=0 then a*x+b*y else b*x-a*y
theorem fast_amp_eq (n : Fin 90) (i : Fin 4) (j : Fin 2) :
    fastAmpBox n i j=targetAmpBox cRef cFrob n i j := by
  simp only [fastAmpBox,targetAmpBox,fast_w_eq]
run_cmd do
  for n in [``midpoint_binding,``fast_w_eq,``fast_amp_eq] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {R}
'''
        f=out/(tag+'AmpMidpoint.lean');f.write_text(src)
        reg[tag]={'module':R+'.AmpMidpoint','source_sha256':sha(f),'readout_sha256':sha(p),'entry_count':120,'denominator':den*2**50}
    m={'scope':'source-only exact rational CW midpoint substitution; no Lean','W_source_sha256':sha(wp),'plan_sha256':sha(plan),'groups':reg,'total_midpoint_entries':120*len(reg)}
    (out/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
    print(len(reg),'groups',m['total_midpoint_entries'],'exact midpoint entries; source-only')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('base',type=Path);p.add_argument('out',type=Path);a=p.parse_args();emit(a.base,a.out)
