from continue_proofs_dec03 import t,w
from pathlib import Path
import json,hashlib,subprocess,sys,fcntl
b=Path('pursuits/mub6');rel=b/'experiments/export_fourier_normal_fits.py';note=b/'notes/fourier-normal-fits.json'
f=w/rel
s=f.read_text().replace('import argparse\n','import argparse\nimport ast\n').replace('from pathlib import Path\n','from pathlib import Path\nimport re\nimport tarfile\n')
a=s.index('def fixed_axes():');c=s.index('def residual(',a)
s=s[:a]+'''def fixed_axes():
    """Read all four 6 × 6 generators in the original SC175 integer-table order."""
    archive = NOTES.parent / "sources/no-four-mubs/nofour-827b4837.tar.gz"
    member = "kernel_atlas/lean/KernelAtlas/X/SC175/T2Data.lean"
    with tarfile.open(archive) as source:
        original = source.extractfile(member).read()
    if hashlib.sha256(original).hexdigest() != "2a87c45670d1b271f53d5b5f45b8b53995fce7e1889371f8327a176e17adc054":
        raise ValueError("unexpected released SC175 tangent data")
    table = original.decode()

    def field(name):
        matches = re.findall(r"^  " + name + r" := (.+)$", table, flags=re.MULTILINE)
        if len(matches) != 1:
            raise ValueError(f"expected one original tangent field {name}")
        return ast.literal_eval(matches[0])

    offset, denominator, packed = field("OT"), field("DT"), field("TpL")
    if (offset, denominator, len(packed)) != (2, 6, 144):
        raise ValueError("unexpected tangent frame layout")
    return [[Fraction(value-offset, denominator) for value in packed[36*k:36*(k+1)]] for k in range(4)]


'''+s[c:]
with (t/'local-delivery.lock').open('a') as guard:
 fcntl.flock(guard,fcntl.LOCK_EX)
 f.write_text(s)
 new=t/'fourier-tube-original-normal-data/source-T2Data-regeneration.json'
 subprocess.run([sys.executable,'-B',f,new],cwd=w,check=True)
 d=json.loads((w/note).read_bytes());assert hashlib.sha256(new.read_bytes()).hexdigest()==d['fits_sha256']
 d['frame_source']={'module':'KernelAtlas.X.SC175.T2Data','source_sha256':'2a87c45670d1b271f53d5b5f45b8b53995fce7e1889371f8327a176e17adc054','entries':144,'offset':2,'denominator':6}
 (w/note).write_text(json.dumps(d,indent=2)+'\n')
 ps=list(map(str,[rel,note]))
 for cmd in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: reproduce all normal fits directly from the released 144-entry SC175 frame','--',*ps]):subprocess.run(['git',*cmd],cwd=w,check=True)
 print('All 97 complete rational fits reproduced from the 144 actual SC175 table entries.',flush=True)
