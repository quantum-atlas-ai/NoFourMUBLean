"""Split original Cap2346 QJac binding into exact checked channel and projection batches.

This only restructures proof bodies. The final interval and jet_bound retain
the original statements and inputs. All candidate modules require kernel replay.
"""
import argparse,hashlib,json,re,shutil
from pathlib import Path
PREFIX="MUB6Joint.PilotBox.SplitJacobianBinding2346"

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def generate(original,columns,out):
    s=original.read_text()
    header=s[s.index("set_option autoImplicit"):s.index("private abbrev src")]
    namespace=f"namespace {PREFIX}"
    end=f"\nend {PREFIX}\n"
    opts=s[s.index("set_option autoImplicit"):s.index(namespace)]
    opening=header[header.index(namespace):]
    dest=out/Path(*PREFIX.split("."));dest.mkdir(parents=True,exist_ok=True)
    jobs=[]
    def write(name,text):
        module=PREFIX+("."+name if name else "")
        f=out/Path(*module.split(".")).with_suffix(".lean");f.parent.mkdir(parents=True,exist_ok=True);f.write_text(text)
        jobs.append(dict(module=module,source_sha256=sha(f)))
    a=s.index("private theorem channels");b=s.index("private def projectedMatch",a)
    c=s.index("private theorem projected_check",b);d=s.index("private theorem matches",c)
    e=s.index("/-- The interval entries",d);f=s.index("/-- The second predictor",e);g=s.index("#print axioms interval",f)
    data=s[:a]+s[b:c]
    data=re.sub(r"(?m)^private (abbrev|def|theorem)",r"\1",data)
    data+="""instance (p : Fin 30) (j : Fin 336) : Decidable (channelMatch p j) := by
  unfold channelMatch
  infer_instance
instance (i : Fin 21) (j : Fin 336) : Decidable (projectedMatch i j) := by
  unfold projectedMatch
  infer_instance
"""+end
    write("Data",data)
    # Parameterize only the exact original arithmetic checks.
    matches=s[d:e].replace("private theorem matches (i","private theorem matched_entries (hc : ∀ p j, channelMatch p j) (hp : ∀ i j, projectedMatch i j) (i").replace("(channels p j)","(hc p j)").replace("exact projected_check i j","exact hp i j")
    interval=s[e:f].replace("theorem interval (H","theorem interval_of_checks (hc : ∀ p j, channelMatch p j) (hp : ∀ i j, projectedMatch i j) (H").replace("(matches i j)","(matched_entries hc hp i j)")
    jet=s[f:g].replace("theorem jet_bound (H","theorem jet_bound_of_checks (hc : ∀ p j, channelMatch p j) (hp : ∀ i j, projectedMatch i j) (H").replace("(interval H inside)","(interval_of_checks hc hp H inside)")
    jet=jet.replace("  simpa only [MixedTensor.dyad_norm, pow_two, mul_assoc] using bound", """  have e1 : ‖(MixedTensor.dyad p p : EuclideanSpace ℝ (Fin 16))‖ = ‖p‖*‖p‖ :=
    MixedTensor.dyad_norm (m:=4) (n:=4) p p
  have e2 : ‖(MixedTensor.dyad (MixedTensor.dyad p p) v : EuclideanSpace ℝ (Fin 336))‖ =
      ‖(MixedTensor.dyad p p : EuclideanSpace ℝ (Fin 16))‖*‖v‖ :=
    MixedTensor.dyad_norm (m:=16) (n:=21) (MixedTensor.dyad p p) v
  have en : (1681855/8192:ℝ)*‖(MixedTensor.dyad (MixedTensor.dyad p p) v : EuclideanSpace ℝ (Fin 336))‖ =
      (1681855/8192:ℝ)*‖p‖^2*‖v‖ := by
    rw [e2,e1,pow_two]
    ring
  exact bound.trans_eq en""")
    audit=s[g:].replace("interval","interval_of_checks").replace("jet_bound","jet_bound_of_checks")
    write("Proof",f"import {PREFIX}.Data\n\n"+header+"open ProjectionChannels (rowMid rowWidth)\nopen QJacChannelData2346 (entry midpointData widthData)\n\n"+matches+interval+jet+audit)
    channels=[]
    for lo in range(0,30,2):
        name=f"ChannelsBatch{lo:02}";channels.append(name)
        body=f"import {PREFIX}.Data\n\n"+opts+namespace+"\nopen MUB6Joint.PilotBox\n"
        for i in range(lo,lo+2):
            body+=f"""
theorem channels_row{i:02} (j : Fin 336) : channelMatch {i} j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 16 21).surjective j
  revert b
  fin_cases a <;> decide +kernel
"""
        write(name,body+end)
    # The independently exact column-transposed candidate already rechecked
    # all integer products against the original saved rows in Python.
    cm=json.loads((columns/"manifest.json").read_text())
    assert cm["exact_projection_entries"]==21*336
    names=[]
    for j in cm["modules"]:
        n=j["module"];name=n.rsplit(".",1)[-1];src=columns/(name+".lean")
        assert sha(src)==j["source_sha256"]
        write(name,src.read_text());names.append(name)
    imports="".join(f"import {PREFIX}.{n}\n" for n in names if "Rows" in n)
    agg=imports+"\n"+opts+namespace+"\nopen MUB6Joint.PilotBox\n"
    for i in range(21):
        agg+=f"""
theorem projected_row{i:02} (j : Fin 336) : projectedMatch {i} j := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 8 42).surjective j
  fin_cases a
"""
        for k in range(8):
            agg+=f"  · exact Fast.Group{k:02}.row{i:02} b\n"
    write("FastProjectedRows",agg+end)
    # Retain the original exact interface; only proofs refer to checked leaves.
    imports="".join(f"import {PREFIX}.{n}\n" for n in ["Data","Proof",*channels,"FastProjectedRows"])
    final=imports+"\n"+header
    final+="private theorem channels (p : Fin 30) (j : Fin 336) : channelMatch p j := by\n  fin_cases p\n"
    final+="".join(f"  · exact channels_row{i:02} j\n"for i in range(30))
    final+="\nprivate theorem projected_check (i : Fin 21) (j : Fin 336) : projectedMatch i j := by\n  fin_cases i\n"
    final+="".join(f"  · exact projected_row{i:02} j\n"for i in range(21))
    # Locate := at the end of each theorem statement, not an inner let.
    final+="\n"+s[e:f].split(" :=\n",1)[0]+" :=\n  interval_of_checks channels projected_check H inside i j\n\n"
    final+=s[f:g].split(" := by\n",1)[0]+" :=\n  jet_bound_of_checks channels projected_check H inside p v\n\n"+s[g:]
    write("",final)
    m=dict(scope="original QJac interval and jet_bound proof-only split candidate",original_source_sha256=sha(original),column_manifest_sha256=sha(columns/"manifest.json"),modules=jobs)
    (out/"manifest.json").write_text(json.dumps(m,indent=2)+"\n");return m
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("original","columns","out"):p.add_argument(n,type=Path)
    a=p.parse_args();print(json.dumps(generate(a.original,a.columns,a.out),indent=2))
