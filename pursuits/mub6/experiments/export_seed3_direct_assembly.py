"""Generate direct scalar budget, physical cancellations, whole-ball envelope and C1 consumer."""
import argparse,gzip,json
from pathlib import Path
from fractions import Fraction as F
from export_seed_c1_tangent import sha,rational

def generate(base,packet,template,joint,out):
    b=json.loads(gzip.decompress(base.read_bytes()));p=json.loads(gzip.decompress(packet.read_bytes()))
    assert b['seed']==p['seed']==3 and p['source']['base_sha256']==sha(base)
    d=p['direct'];assert d['passes']
    w=F(b['lower']['W']);a=F(d['u']);beta=F(d['beta']);x=F(d['x']);tau=F(d['tau']);r=F(d['r'])
    assert F(d['rate'])==w*F(7,2)*x*(a*r+beta*r*r/2+x*tau)
    stem='QatlibOpenQuestions.OpenQuestions.MUB6.'
    ns='QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed3'
    out.mkdir(parents=True,exist_ok=True);items=[]
    def put(n,s,module=True):
        f=out/(n+'.lean');f.write_text(s);items.append(dict(module=(stem if module else 'MUB6Joint.')+n,isModule=module,source_sha256=sha(f)))
    text=(template/'SeedAtlasSeedTwoDirectBudget.lean').read_text().replace('SeedTwoRelaxedBudget','Seed0003SourceData').replace('Seed2','Seed3')
    start=text.index('def directRate');end=text.index('theorem direct_budget_passes',start)
    text=text[:start]+f"""def directRate : ℚ := ({rational(w*F(7,2))})*({rational(x)})*
  (({rational(a)})*source.r+({rational(beta)})*source.r^2/2+({rational(x)})*({rational(tau)}))
def directBudget : Bounds := {{ source with
  u := {rational(a)}, x := {rational(x)}, beta := {rational(beta)}, tau := {rational(tau)},
  c := directRate/source.r, d := 0, l3 := 0, a2 := 0, l3a := 0,
  t3 := {rational(F(d['t3']))}, t4 := {rational(F(d['t4']))}, l5 := {rational(F(d['l5']))},
  gapP := {rational(F(d['gapP']))}, gapU := {rational(F(d['gapU']))} }}
"""+text[end:]
    put('SeedAtlasSeed0003DirectBudget',text)
    def adapt(s):
        return s.replace('SeedAtlasSeedTwo','SeedAtlasSeed0003').replace('Seed2','Seed3').replace('Record0002','Record0003').replace('CubicData','RawThird')
    s=adapt((joint/'SeedAtlasSeedTwoProjectionCancellation.lean').read_text())
    s=s.replace('open ExactCenterGram.Seed3 (physical_left)','open ExactCenterGram.Seed3.TangentPhysicalBridge (physical_left)')
    put('SeedAtlasSeed0003ProjectionCancellation',s)
    s=adapt((joint/'SeedAtlasSeedTwoDirectEnvelope.lean').read_text())
    s=s.replace('open ExactCenterGram.Seed3 (physical_left physical_inverse_norm_strong)','open ExactCenterGram.Seed3.TangentPhysicalBridge (physical_left physical_inverse_norm)')
    s=s.replace('physical_inverse_norm_strong','physical_inverse_norm')
    for old,new in [('47/10',rational(F(d['t3']))),('92 450',f"({rational(F(d['t4']))}) ({rational(F(d['l5']))})"),('27/10000',rational(tau)),('651/500',rational(beta)),('1302/1000',rational(beta)),('1000001/1000000',rational(x)),('7/5',rational(w))]:
        s=s.replace(old,new)
    s=s.replace('rw [show ((699/500):ℝ)=(699/500) by norm_num]','')
    # Rational syntax must be parenthesized when used as a function argument.
    s=s.replace(f'(directBudget.r:ℝ) ({rational(F(d["t3"]))})',f'(directBudget.r:ℝ) ({rational(F(d["t3"]))})')
    put('SeedAtlasSeed0003DirectEnvelope',s)
    s=adapt((joint/'SeedTwoC1.lean').read_text()).replace('open ExactCenterGram (normalJac)','open ExactCenterGram (normalJac)')
    # The independent source lock has only source data and direct budget, not
    # intermediate historical Seed2 gauge/relaxed budget declarations.
    s=s.replace('directBudget,WholeBall.Seed3.relaxedBudget,WholeBall.Seed3.gaugeBudget','directBudget')
    s=s.replace('second ordinary seed','third ordinary seed')
    put('SeedThreeC1',s,False)
    manifest=dict(seed=3,base_sha256=sha(base),projected_sha256=sha(packet),modules=items,remaining='actual kernel checks; final independent source consumer')
    (out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');return manifest
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    for x in ('base','packet','template','joint','out'):ap.add_argument(x,type=Path)
    a=ap.parse_args();print(json.dumps(generate(a.base,a.packet,a.template,a.joint,a.out),indent=2))
