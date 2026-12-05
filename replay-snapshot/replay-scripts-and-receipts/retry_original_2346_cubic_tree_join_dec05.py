"""Reuse the already proved children of the original cubic cap without recursive reduction."""
import re
import time

from assemble_actual_sc175_upper_join import put
from continue_proofs_dec03 import build, t

project = t/'group00-geometry-qa'
folder = project/'MUB6Joint/PilotBox/Cap2346CubicCap'
original = folder/'Complete.lean'
job = 'group00-2346-complete-checked-weighted-cubic-tree'


def prepare():
    s = original.read_text()
    start = 'open CapBoxRange CapBoxTree\n'
    theorem = """
private theorem join_checked (test : Fin 3 → Box → Bool)
    (b : Box) (i : Fin 4) (l r : Tree) {bL bR : Box}
    (hl : check test bL l = true) (hr : check test bR r = true)
    (el : left b i (midpoint b i) = bL) (er : right b i (midpoint b i) = bR) :
    check test b (.branch i l r) = true := by
  change (check test (left b i (midpoint b i)) l &&
    check test (right b i (midpoint b i)) r) = true
  rw [el, er]
  exact Bool.and_eq_true_iff.mpr ⟨hl, hr⟩
"""
    assert s.count(start)==1
    s = s.replace(start,start+theorem,1)
    if 'import Mathlib.Tactic.FinCases\n' not in s:
        s=s.replace('import Lean.Util.CollectAxioms','import Mathlib.Tactic.FinCases\nimport Lean.Util.CollectAxioms',1)
    for node,axis,l,r in re.findall(r'^def node(\d+) : Tree := .branch (\d) (\w+) (\w+)',s,re.M):
        pattern = rf'(^theorem passNode{node} : [^\n]+ := by\n)  apply Bool.and_eq_true_iff.mpr\n  exact ⟨(\w+), (\w+)⟩'
        source = re.search(pattern,s,re.M)
        assert source,node
        source_text,head,hl,hr = source[0],source[1],source[2],source[3]
        result = head+f"""  exact join_checked cubicTest _ {axis} {l} {r} {hl} {hr}
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)"""
        assert s.count(source_text)==1
        s=s.replace(source_text,result,1)
    assert s.count('exact join_checked cubicTest')==14
    out = t/'original-cubic-cap-2346-check-children-without-reduction.lean'
    put(out,s.encode())
    return out


def retry():
    staged = prepare()
    marker, log = (t/(job+e) for e in ('.exit','.log'))
    while not (marker.is_file() and log.is_file() and marker.stat().st_mtime_ns>=log.stat().st_mtime_ns):
        time.sleep(25)
    if marker.read_text().strip()=='0':
        return
    put(t/'original-cubic-cap-2346-join-before-retry.lean',original.read_bytes())
    original.write_bytes(staged.read_bytes())
    build(job,project,['MUB6Joint.PilotBox.Cap2346CubicCap.Complete'],4)


if __name__ == '__main__':
    retry()
