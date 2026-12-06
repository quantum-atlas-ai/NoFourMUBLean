"""Proof-only column-oriented replay of the original Cap2346 projected quartic rows.

All integers are taken verbatim from the pinned source arrays. The generated
Lean modules independently bind columns to original lookup functions, then
check the same two exact integer equalities for each projected matrix entry.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

PREFIX="MUB6Joint.PilotBox.SplitQuarticBinding2346"
NS=PREFIX+".Fast"


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def arrays(source,stem,n,m):
    table={}
    for i,raw in re.findall(r"(?:private )?def "+re.escape(stem)+r"(\d\d)\s*:\s*Array Int\s*:=\s*#\[(.*?)\]",source,re.S):
        row=[int(x.strip()) for x in raw.split(",")]
        assert len(row)==m
        table[int(i)]=row
    assert set(table)==set(range(n)),(stem,len(table))
    return [table[i] for i in range(n)]


def literal(rows):
    return "!["+ ",\n  ".join("["+",".join(map(str,row))+"]" for row in rows)+"]"


def generate(source,consumer,out):
    ch=source/"QuarticChannelData2346.lean"
    pj=source/"FrobeniusRowDataQuartic2346.lean"
    invp=source/"TangentArithmetic2346.lean"
    mid=arrays(ch.read_text(),"midpointDataRow",30,256)
    width=arrays(ch.read_text(),"widthDataRow",30,256)
    pm=arrays(pj.read_text(),"midpoint",21,256)
    pw=arrays(pj.read_text(),"width",21,256)
    scale=int(re.search(r"def scale\s*:\s*Int\s*:=\s*(\d+)",pj.read_text())[1])
    common=int(re.search(r"abbrev common\s*:\s*ℤ\s*:=\s*(\d+)",consumer.read_text())[1])
    raw=invp.read_text().split("def inverse : Inverse :=",1)[1].split("def caps",1)[0]
    inv=[[int(x.strip()) for x in z.split(",")] for z in re.findall(r"!\[([^\[\]]+)\]",raw)]
    assert len(inv)==21 and all(len(r)==30 for r in inv)
    for i in range(21):
        for j in range(256):
            assert sum(inv[i][p]*mid[p][j] for p in range(30))*scale==pm[i][j]*common
            assert sum(abs(inv[i][p])*width[p][j] for p in range(30))*scale==pw[i][j]*common
    out.mkdir(parents=True,exist_ok=True)
    jobs=[]
    def write(name,text):
        f=out/(name+".lean");f.write_text(text+"\n")
        jobs.append(dict(module=PREFIX+"."+name,source_sha256=sha(f)))
    head="""set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Matrix
"""
    common_src=f"""import {PREFIX}.Data
import Lean.Util.CollectAxioms
{head}
namespace {NS}
open MUB6Joint.PilotBox
open TangentArithmetic

def listDot (a b : List ℤ) : ℤ := (List.zipWith (· * ·) a b).sum

theorem listDot_eq {{n : ℕ}} (a b : List ℤ) (ha : a.length=n) (hb : b.length=n) :
    (∑ k : Fin n, a.getD k.val 0*b.getD k.val 0)=listDot a b := by
  induction n generalizing a b with
  | zero =>
    simp only [List.length_eq_zero_iff] at ha hb
    subst a b
    simp [listDot]
  | succ n ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.length_cons,Nat.succ.injEq] at ha hb
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero,Fin.val_succ,List.getD_cons_zero,List.getD_cons_succ,
          listDot,List.zipWith_cons_cons,List.sum_cons]
        exact congrArg (fun t : ℤ => x*y+t) (ih xs ys ha hb)

def invRows : Fin 21 → List ℤ := {literal(inv)}
def absInvRows : Fin 21 → List ℤ := {literal([list(map(abs,r)) for r in inv])}
theorem inv_lengths : ∀ i, (invRows i).length=30 := by decide +kernel
theorem abs_inv_lengths : ∀ i, (absInvRows i).length=30 := by decide +kernel
theorem inv_bind (i : Fin 21) : invRows i = List.ofFn (fun p : Fin 30 => inv i p) := by
  fin_cases i <;> decide +kernel
theorem abs_inv_bind (i : Fin 21) : absInvRows i = List.ofFn (fun p : Fin 30 => absInt (inv i p)) := by
  fin_cases i <;> decide +kernel

theorem get_ofFn {{n : ℕ}} (f : Fin n → ℤ) (i : Fin n) :
    (List.ofFn f).getD i.val 0=f i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt]
  rfl

end {NS}"""
    write("FastDotCommon",common_src)
    for group in range(8):
        label=f"FastProjectedGroup{group:02}";ns=NS+f".Group{group:02}"
        cols=[[mid[p][group*32+j] for p in range(30)] for j in range(32)]
        wcols=[[width[p][group*32+j] for p in range(30)] for j in range(32)]
        header=f"""import {PREFIX}.FastDotCommon
import Lean.Util.CollectAxioms
{head}
namespace {ns}
open MUB6Joint.PilotBox
open TangentArithmetic
open {NS} (listDot listDot_eq invRows absInvRows inv_lengths abs_inv_lengths inv_bind abs_inv_bind get_ofFn)

def midCols : Fin 32 → List ℤ := {literal(cols)}
def widthCols : Fin 32 → List ℤ := {literal(wcols)}
def col (b : Fin 32) : Fin 256 := MixedTensor.order 8 32 ({group},b)
theorem mid_length : ∀ b, (midCols b).length=30 := by decide +kernel
theorem width_length : ∀ b, (widthCols b).length=30 := by decide +kernel
theorem mid_bind (b : Fin 32) : midCols b = List.ofFn (fun p : Fin 30 => MUB6Joint.PilotBox.QuarticChannelData2346.entry MUB6Joint.PilotBox.QuarticChannelData2346.midpointData p.val (col b).val) := by
  fin_cases b <;> decide +kernel
theorem width_bind (b : Fin 32) : widthCols b = List.ofFn (fun p : Fin 30 => MUB6Joint.PilotBox.QuarticChannelData2346.entry MUB6Joint.PilotBox.QuarticChannelData2346.widthData p.val (col b).val) := by
  fin_cases b <;> decide +kernel

theorem match_entry (i : Fin 21) (b : Fin 32)
    (hm : listDot (invRows i) (midCols b)*FrobeniusSplitOperatorQuartic2346.scale =
      FrobeniusSplitOperatorQuartic2346.midpoint i (col b)*common)
    (hw : listDot (absInvRows i) (widthCols b)*FrobeniusSplitOperatorQuartic2346.scale =
      FrobeniusSplitOperatorQuartic2346.width i (col b)*common) : projectedMatch i (col b) := by
  unfold projectedMatch
  constructor
  · rw [←listDot_eq _ _ (inv_lengths i) (mid_length b)] at hm
    simpa only [inv_bind,mid_bind,get_ofFn] using hm
  · rw [←listDot_eq _ _ (abs_inv_lengths i) (width_length b)] at hw
    simpa only [abs_inv_bind,width_bind,get_ofFn] using hw

end {ns}"""
        write(label+"Data",header)
        # Keep row declarations separate from column transport to avoid replaying
        # the arithmetic when later interface proofs are repaired.
        for start in range(0,21,3):
            stop=min(start+3,21);name=label+f"Rows{start:02}"
            s=f"""import {PREFIX}.{label}Data
{head}
namespace {ns}
open MUB6Joint.PilotBox
open {NS} (listDot invRows absInvRows)
"""
            for i in range(start,stop):
                s+=f"""
theorem row{i:02} (b : Fin 32) : projectedMatch {i} (col b) := by
  have hm : ∀ b : Fin 32, listDot (invRows {i}) (midCols b)*FrobeniusSplitOperatorQuartic2346.scale =
      FrobeniusSplitOperatorQuartic2346.midpoint {i} (col b)*common := by decide +kernel
  have hw : ∀ b : Fin 32, listDot (absInvRows {i}) (widthCols b)*FrobeniusSplitOperatorQuartic2346.scale =
      FrobeniusSplitOperatorQuartic2346.width {i} (col b)*common := by decide +kernel
  exact match_entry {i} b (hm b) (hw b)
"""
            s+=f"\nend {ns}"
            write(name,s)
    manifest=dict(scope="Proof-only exact column transpose and list-dot projection; original statements/integers unchanged; actual Lean required",
                  original={x.name:sha(x) for x in [ch,pj,invp,consumer]},modules=jobs,
                  exact_projection_entries=21*256)
    (out/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
    return manifest


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path);p.add_argument("consumer",type=Path);p.add_argument("output",type=Path)
    a=p.parse_args();r=generate(a.source,a.consumer,a.output)
    print(r["exact_projection_entries"],"entries;",len(r["modules"]),"modules")
