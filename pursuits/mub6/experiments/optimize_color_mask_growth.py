"""Bounded cost-aware proposal search for a conservative one-round graph.

Grow only masks which remain independent in the ORIGINAL captured O graph.
Original O/U edges are preserved, and the new graph is always formed from
these masks and the original five-choice rows. A fresh Lean certificate is
required; numerical optimization is not a proof. No original input is edited.
"""
import argparse
from collections import Counter
import hashlib,json
from pathlib import Path
from screen_monotone_color_graph import table,sha

def bits(word):
    while word:
        lo=word&-word
        yield lo.bit_length()-1
        word-=lo

def score(word,joint,w):
    return word.bit_count()+(w-1)*(word&joint).bit_count()

def build(graph,source,numeric,output,weight=8,passes=2):
    old=json.loads(graph.read_text());text=source.read_text();O,U,ranks,domains,M,choices=(table(text,k)for k in ('orth','cross','rankValue','domain','mask','choiceIndex'))
    n=len(O);full=(1<<n)-1;assert O==[int(x,16)for x in old['O']] and U==[int(x,16)for x in old['U']];assert ranks==[0]*n and domains==[full] and len(choices)==5*n
    JO=[0]*n;JU=[0]*n
    for i in range(n):
        r=json.loads((numeric/f'PhysicalRow{i:04}.json').read_text())['row']
        assert r['index']==i
        for kind,graph0,J in [('O',O,JO),('U',U,JU)]:
            for k in r['joint_hints'][kind]:
                j=int(k);assert i<=j<n and not(graph0[i]>>j&1)
                J[i]|=1<<j;J[j]|=1<<i
    used=[0]*len(M);F=[0]*n;C=[0]*n;IC=[0]*n
    for i,mask in enumerate(M):
        for j in bits(mask):
            assert O[j]&mask==0
            F[j]|=mask
    for v in range(n):
        for k in range(5):
            j=choices[5*v+k];assert 0<=j<len(M)
            used[j]|=1<<v;C[v]|=M[j]
        assert U[v]&~C[v]==0
        for j in bits(C[v]):IC[j]|=1<<v
    def actual_graph():
        return [full^x for x in F],[C[v]&IC[v] for v in range(n)]
    def metrics():
        o,u=actual_graph();d={}
        for kind,old,new,J in [('O',O,o,JO),('U',U,u,JU)]:
            assert all(a&~b==0 for a,b in zip(old,new))
            for i in range(n):
                missing=(full^new[i])&~((1<<i)-1)
                d[f'joint{kind}']=d.get(f'joint{kind}',0)+(missing&J[i]).bit_count()
                d[f'direct{kind}']=d.get(f'direct{kind}',0)+(missing&~J[i]).bit_count()
        d['cost']=sum(v*(weight if k.startswith('joint')else 1)for k,v in d.items())
        return d
    def options(v,j):
        if C[v]>>j&1:return [None]
        return [m for m in sorted(set(choices[5*v:5*v+5]))if M[m]&O[j]==0]
    def add_mask(m,j):
        assert not(M[m]>>j&1) and M[m]&O[j]==0
        old=M[m];new=old|(1<<j);M[m]=new
        for i in bits(old):F[i]|=1<<j
        F[j]|=new
        for v in bits(used[m]):C[v]|=1<<j
        IC[j]|=used[m]
    # Predict the exact affected O/U pairs of at most two insertions. No
    # acceptance depends on a floating objective or a sampled edge.
    def eval_edits(edits):
        changes={}
        for m,j in edits:
            changes[m]=changes.get(m,M[m])|(1<<j)
        for m,new in changes.items():
            if any(O[i]&new for i in bits(new^M[m])):return None
        df={};dc={}
        for m,new in changes.items():
            delta=new^M[m]
            for i in bits(delta):
                df[i]=df.get(i,0)|(new&~F[i]);dc[i]=dc.get(i,0)|(used[m]&~IC[i])
            for i in bits(M[m]):df[i]=df.get(i,0)|(delta&~F[i])
        ocost=0;ucost=0
        # Each newly forbidden unordered O pair once, including diagonals.
        for i,d in df.items():
            a=d&~((1<<i)-1)
            ocost+=score(a,JO[i],weight)
        # dc[j] are all vertices whose cover newly includes j. New U edges
        # need mutual inclusion, either already true or added in this edit.
        for j,vv in dc.items():
            for i in bits(vv):
                if ((C[j]>>i&1) or (dc.get(i,0)>>j&1)) and not((C[i]>>j&1) and (C[j]>>i&1)):
                    # Count a pair with both directed gains only once.
                    if (dc.get(i,0)>>j&1) and i<j:continue
                    ucost+=weight if JU[j]>>i&1 else 1
        return ucost-ocost,ocost,ucost
    base=metrics();accepted=[];attempts=0
    for p in range(passes):
        pass_count=0
        # First prefer pairs with original joint-U witness; after that the
        # same bounded traversal may also consider cheap direct pairs.
        for i in range(n):
            for j in bits(JU[i]&~((1<<i)-1)):
                if (C[i]>>j&1)and(C[j]>>i&1):continue
                opts_i=options(i,j);opts_j=options(j,i)
                best=None
                for a in opts_i:
                    for b in opts_j:
                        edits=tuple(sorted(set([(a,j)]if a is not None else [])|set([(b,i)]if b is not None else [])))
                        if not edits:continue
                        attempts+=1;v=eval_edits(edits)
                        if v is not None and v[0]>0 and (best is None or v>best[0]):best=(v,edits)
                if best is None:continue
                v,edits=best
                for m,j0 in edits:
                    if not(M[m]>>j0&1):add_mask(m,j0)
                assert (C[i]>>j&1) and (C[j]>>i&1)
                accepted.append({'pair':[i,j],'insertions':edits,'cost_reduction':v[0]});pass_count+=1
        print('pass',p,'accepted',pass_count,'metrics',metrics(),flush=True)
        if not pass_count:break
    # Final recomputation, not relying on mutable cached F/C/IC.
    f=[0]*n;c=[0]*n;ic=[0]*n
    for m in M:
        for i in bits(m):
            assert O[i]&m==0
            f[i]|=m
    for i in range(n):
        for k in range(5):c[i]|=M[choices[5*i+k]]
        for j in bits(c[i]):ic[j]|=1<<i
    assert f==F and c==C and ic==IC
    on,un=actual_graph();assert all(x&~y==0 for x,y in zip(O,on)) and all(x&~y==0 for x,y in zip(U,un))
    for i in range(n):
        assert un[i]&~C[i]==0
        for j in range(n):assert (on[i]>>j&1)==(on[j]>>i&1) and (un[i]>>j&1)==(un[j]>>i&1)
    final=metrics();assert final['cost']<=base['cost'];assert sum(x['cost_reduction']for x in accepted)==base['cost']-final['cost']
    output.mkdir(parents=True,exist_ok=False)
    result={'scope':'Exact source-bound conservative graph mask-growth numerical candidate, no Lean proof','original_graph_sha256':sha(graph),'original_color_sha256':sha(source),'joint_weight':weight,'passes':passes,'attempted_insertions':attempts,'accepted':accepted,'before':base,'after':final,'O':[hex(x)for x in on],'U':[hex(x)for x in un],'masks':[hex(x)for x in M],'choices':choices,'rank':ranks,'domain':[hex(x)for x in domains]}
    (output/'result.json').write_text(json.dumps(result,indent=2)+'\n');print('total reductions',base['cost']-final['cost'], 'accepted',len(accepted))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('graph','color_source','numeric','output'):p.add_argument(k,type=Path)
    p.add_argument('--joint-weight',type=int,default=8);p.add_argument('--passes',type=int,default=2);a=p.parse_args();assert a.joint_weight>=1 and a.passes>=1;build(a.graph,a.color_source,a.numeric,a.output,a.joint_weight,a.passes)
