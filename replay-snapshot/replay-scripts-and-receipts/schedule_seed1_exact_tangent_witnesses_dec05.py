"""Bind the extra exact seed-1 tangent checks to the original CT nodes in Lean."""
from hashlib import sha256
import json
from pathlib import Path

from assemble_actual_sc175_upper_join import put
from continue_proofs_dec03 import build,t
from retain_ordered_fourier_stage import read_audit

area=t/'seed1-from-original-source-stagec'
arithmetic=t/'seed0-light-qa'
prefix = 'MUB6Joint.SecondArithmetic'
folder = arithmetic.joinpath(*prefix.split('.'))
scope = 'NoFourMUBs.KernelAtlas.Seed1Check'


def ct_address(coord,d,k):
    remaining=3-d
    root=k//16
    block=(k//(2**(d+1)))%(2**remaining)
    return f'T{coord}_{root}'+''.join('.r' if block&(1<<b) else '.l'
                                    for b in range(remaining-1,-1,-1))


def stage():
    receipt=json.loads((area/'window00-00-retested-source-tangent-directions.json').read_bytes())
    assert receipt['prior_uncovered']==890 and receipt['resolved']==105 and receipt['remaining']==785
    numeric=area/'numeric'
    data=(numeric/'Data.lean').read_text()
    assert data.count('import KernelAtlas.Tables\n')==1
    data=data.replace('import KernelAtlas.Tables\n','import KernelAtlas.SC175Replay.Numerics\n',1)
    put(folder/'Data.lean',data.encode())
    shape=(numeric/'T2Data.lean').read_text()
    old='import KernelAtlas.Seed1Check.Data\nimport KernelAtlas.Tangent2K\n'
    assert shape.count(old)==1
    shape=shape.replace(old,'import '+prefix+'.Data\n',1)
    put(folder/'Tangent.lean',shape.encode())
    source_modules={}
    checks=list(receipt['witnesses'].items())
    assert len(checks)==104
    for left in range(0,len(checks),26):
        chunk=checks[left:left+26]
        name=f'Extra{left//26:02}'
        ns=scope+'.'+name
        code=f"""import {prefix}.Tangent
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace {ns}
open NoFourMUBs.KernelAtlas

"""
        declarations=[]
        for index,(key,item) in enumerate(chunk,start=left):
            depth, packed = map(int,key.split(','))
            k=[packed//(192**i)%192 for i in range(5)]
            nodes=[ct_address(i,depth,a) for i,a in enumerate(k,1)]
            added='cfg.W0'
            for node in nodes:
                added=f'({added}.add {node}.v)'
            label=f'check{index:03}'
            declarations.append(label)
            code+=f"""/-- Exact integer tangent check of the published seed-1 bin centred at {tuple(k)}. -/
theorem {label} : tang2B cfg t2cfg {depth} {item['hint']} {added}
    (rowv cfg.W0 {' '.join(nodes)}) = true := by
  decide +kernel

#print axioms {label}

"""
        code+='run_cmd do\n  for decl in ['+', '.join(chr(96)*2+x for x in declarations)+'''] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
'''+f'\nend {ns}\n'
        put(folder/(name+'.lean'),code.encode())
        source_modules[prefix+'.'+name]=[ns+'.'+a for a in declarations]
    return source_modules


def main():
    modules=stage()
    report={}
    for module,names in modules.items():
        build('seed1-exact-tangent-'+module.rsplit('.',1)[1],arithmetic,[module],4)
        report[module]=[read_audit(arithmetic,module,name) for name in names]
    put(area/'verified-104-tangent-checks.json',(json.dumps(report,indent=2)+'\n').encode())


if __name__=='__main__':
    main()
