"""Check all graph rows against the exact published constant declarations independently of their geometric imports."""
from pathlib import Path
import hashlib,json,re,shutil,subprocess,sys
p=Path.cwd();base=p/'packed-qa/KernelAtlas/X/SC175';cert=base/'ColorCertificate';cert.mkdir(exist_ok=True)
up=Path('../mub6-intake-20261201/no-four');rev='827b48379bf52fc0272654afe54f682f7eb77036'
name='kernel_atlas/lean/KernelAtlas/X/SC175/Rows2.lean'
source=subprocess.check_output(['git','-C',str(up),'show',rev+':'+name])
assert hashlib.sha256(source).hexdigest()=='efc53649b260c988e6292ffc055ab206ad482502404dabbb65daa8cbd2a899d3'
mark=b'set_option maxRecDepth 100000\n';old=source[:source.index(mark)];body=source[len(old):]
assert old.count(b'import ')==2 and b'def ' not in old and body.count(b'noncomputable def ')==818
lite='local notation "ℕ" => Nat\nnamespace NoFourMUBs.KernelAtlas.X.SC175\n'.encode()+body
(base/'Rows2.lean').write_bytes(lite)
for name in ['Checks.lean','Data.lean']:
 f=p/'sc175-color-proof/KernelAtlas/X/SC175/ColorCertificate'/name;shutil.copy2(f,cert/name)
text='''import KernelAtlas.X.SC175.Rows2
import KernelAtlas.X.SC175.ColorCertificate.Checks
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate

private noncomputable def sameRow (v : Nat) : Bool := (oR2 v == orth v) && (uR2 v == cross v)

private theorem checked : rowsPass sameRow 0 408 = true := by decide +kernel

/-- All original row-tree lookups agree with the two bit masks used by the SC175 coloring. -/
theorem source_rows (v : Nat) (hv : v < 408) : oR2 v = orth v ∧ uR2 v = cross v := by
  have cell := (List.all_eq_true.mp checked) v (List.mem_range.mpr hv)
  simpa [sameRow] using cell

#print axioms source_rows
run_cmd do
  for ax in ← Lean.collectAxioms QQsource_rows do
    unless #[QQpropext, QQClassical.choice, QQQuot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
'''.replace('QQ',chr(96)*2)
(cert/'SourceRows.lean').write_text(text)
(p/'sc175-color-proof/KernelAtlas/X/SC175/ColorCertificate/SourceRows.lean').write_text(text)
print(len(body),'bytes of original row declarations, pure data and row proof prepared',flush=True)
