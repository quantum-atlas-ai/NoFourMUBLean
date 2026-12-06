"""Exact source inventory for every retained physical cap and original used group.

This is an input ledger for distributed *future* physical proofs, not a kernel
certificate. No cap is considered proved merely by being present here.
The original atlas and the actual kernel-verified tag source hashes are both
required. Preserve original owners and slot numbers (edge owner = 2775).
"""
import argparse
from collections import Counter
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import re
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256, ROOT, decode_dyadic

TAG_DIR=ROOT/'pursuits/mub6/formalization/joint/MUB6Joint/Mixed/SelectedTargets'
TAG_RECEIPT=ROOT/'pursuits/mub6/notes/selected-atlas-all-target-index-kernel-20261206.json'
PREFIX='MUB6Joint.Mixed.SelectedTargets.'

def canonical(v):
    return json.dumps(v,sort_keys=True,separators=(',',':')).encode()

def sha(v):
    return hashlib.sha256(v).hexdigest()

def digest(p):
    return sha(p.read_bytes())

def exact_h(h):
    if type(h) is int:
        z=Fraction(h)
    elif type(h) is str:
        z=decode_dyadic(h)
    else:
        raise ValueError('height is not original integer or dyadic literal')
    assert z>0
    return [z.numerator,z.denominator]

def permutation(p,n):
    assert len(p)==n and len(set(p))==n and all(type(x) is int and 0<=x<6 for x in p)
    return p+[i for i in range(6) if i not in p]

def load_actual_tags(tag_dir,receipt):
    proof=json.loads(receipt.read_text());assert proof['original_atlas_sha256']==EXPECTED_SHA256
    modules=proof['modules'];source_hashes={};rows={};edge={}
    for f in [tag_dir/'Core.lean',*sorted(tag_dir.glob('SeedBatch*.lean')),*sorted(tag_dir.glob('EdgeBatch*.lean'))]:
        name=PREFIX+f.stem;h=digest(f);assert modules[name]['source_sha256']==h,name
        assert 'exit=0' in modules[name]['time'],name
        source_hashes[name]=h;txt=f.read_text()
        if f.stem=='Core':
            omitted=json.loads(re.search(r'^def omitted : List Nat := (\[.*\])$',txt,re.M)[1]);continue
        def parse(t):return [(int(g),k,int(j))for g,k,j in re.findall(r'⟨(\d+), \.(T[013]), (\d+)⟩',t)]
        if f.stem.startswith('SeedBatch'):
            for i,t in re.findall(r'^def tags(\d+) : List CapTag := (\[.*\])$',txt,re.M):
                j=int(i);assert j not in rows;rows[j]=parse(t)
        else:
            match=re.search(r'^def edgeTags(\d+) : List CapTag := (\[.*\])$',txt,re.M);assert match
            lo=int(match[1]);assert lo not in edge;edge[lo]=parse(match[2])
    el=[]
    for lo,part in sorted(edge.items()):assert lo==len(el);el.extend(part)
    rows[2775]=el
    assert set(rows)==set(range(2776))-set(omitted)
    assert len(rows)==2758 and sum(map(len,rows.values()))==proof['kept_cap_count']==117132
    return proof,omitted,rows,source_hashes

def normalize_group(g,keep,edge):
    k=g['kind'];target=g['target'];wind=g['wind']
    assert k in ['T0','T1','T3'] and type(target) is int
    if k=='T3':assert not edge and target==0
    else:assert target in keep and target!=2775
    if edge:assert k=='T1'
    assert len(wind)==(3 if k=='T3' else 4) and all(type(x) is int for x in wind)
    shape={a:b for a,b in g.items() if a!='boxes'}
    item={'original_group_geometry':shape,'geometry_sha256':sha(canonical(shape)),'full_original_group_sha256':sha(canonical(g))}
    if k!='T0':
        assert g['g'] in ['id','conj','T','conjT']
        item.update(full_rows=permutation(g['rows'],3),full_cols=permutation(g['cols'],3))
    else:assert set(shape)=={'kind','target','wind'}
    return item

def owner_row(owner,raw,tags,keep):
    edge=owner==2775;caps=raw['caps']['caps'];groups=raw['transfers'];used=sorted({c['group_index']for c in caps})
    assert all(type(i) is int and 0<=i<len(groups) for i in used)
    assert len(caps)==len(tags)
    payload={str(i):normalize_group(groups[i],keep,edge)for i in used}
    out=[]
    for j,(cap,tag) in enumerate(zip(caps,tags,strict=True)):
        i,kind,target=tag
        assert cap['group_index']==i and (groups[i]['kind'],groups[i]['target'])==(kind,target),(owner,j)
        assert len(cap['v'])==4 and all(type(x) is int for x in cap['v']) and any(cap['v'])
        assert type(cap['weighted_target']) is bool and type(cap['mode']) is str
        if edge:assert cap['weighted_target'] and cap['mode']=='local_sphere'
        if kind=='T3':
            align=cap['t3_alignment'];assert len(align['wind'])==36 and all(type(x)is int for x in align['wind'])
            assert permutation(align['rows'],6)==align['rows'] and permutation(align['cols'],6)==align['cols']
            assert payload[str(i)]['geometry_sha256']==cap['t3_group_sha256']
        else:assert not any(k.startswith('t3_') for k in cap)
        out.append({'slot':j,'group_index':i,'kind':kind,'target':target,'height_num_den':exact_h(cap['h']),
                    'original_cap':cap,'original_cap_sha256':sha(canonical(cap))})
    return {'original_owner':owner,'owner_kind':'edge' if edge else 'seed','radius':raw['r'],'original_row_sha256':sha(canonical(raw)),
            'declared_group_count':len(groups),'used_groups':payload,'caps':out}

def run(atlas,tag_dir,tag_receipt,out,verify):
    assert digest(atlas)==EXPECTED_SHA256
    source=json.loads(gzip.decompress(atlas.read_bytes()));assert len(source['seeds'])==2775 and len(source['edge'])==1 and not source['records']
    proof,omitted,tags,tag_hashes=load_actual_tags(tag_dir,tag_receipt);keep=set(tags)
    all_rows=[]
    for raw in [*source['seeds'],*source['edge']]:
        all_rows.append([[j,c['group_index'],raw['transfers'][c['group_index']]['kind'],raw['transfers'][c['group_index']]['target']]for j,c in enumerate(raw['caps']['caps'])])
    assert sha(json.dumps(all_rows,separators=(',',':')).encode())==proof['cap_target_rows_sha256']
    rowmeta={};slot_counts=Counter();group_counts=Counter();strata=Counter();source_mode=Counter();declared=unused=0
    out.mkdir(exist_ok=True,parents=True)
    for owner in sorted(keep):
        raw=source['edge'][0] if owner==2775 else source['seeds'][owner]
        item=owner_row(owner,raw,tags[owner],keep);b=canonical(item)+b'\n';packed=gzip.compress(b,compresslevel=3,mtime=0)
        p=out/f'owner{owner:04d}.json.gz'
        if verify:assert p.read_bytes()==packed,owner
        else:p.write_bytes(packed)
        cnt=Counter(c['kind']for c in item['caps']);gr=Counter(g['original_group_geometry']['kind']for g in item['used_groups'].values())
        slot_counts.update(cnt);group_counts.update(gr);declared+=item['declared_group_count'];unused+=item['declared_group_count']-len(item['used_groups'])
        for c in item['caps']:
            original=c['original_cap'];strata[(item['owner_kind'],c['kind'],original['mode'],original['weighted_target'])]+=1
        if owner!=2775:source_mode[(raw['o'],raw['gauge'],raw['k'])]+=1
        rowmeta[str(owner)]={'file':p.name,'sha256':sha(packed),'uncompressed_sha256':sha(b),'source_row_sha256':item['original_row_sha256'],
            'cap_count':len(item['caps']),'slot_kinds':dict(cnt),'used_group_count':len(item['used_groups']),'group_kinds':dict(gr),'unused_group_count':item['declared_group_count']-len(item['used_groups'])}
    assert sum(slot_counts.values())==117132 and rowmeta['2775']['cap_count']==19611
    assert len(rowmeta)==2758 and len(omitted)==18
    outdata={'scope':'source-exact physical task ledger; no physical transfer, original sphere coverage, C1, local Stage C or global proof is implied',
      'atlas_sha256':EXPECTED_SHA256,'original_cap_target_rows_sha256':proof['cap_target_rows_sha256'],'kernel_index_receipt_sha256':digest(tag_receipt),'actual_tag_source_hashes':tag_hashes,
      'original_seed_count':2775,'retained_seed_count':2757,'edge_owner':2775,'omitted_seed_indices':omitted,'slot_counts':dict(slot_counts),'used_group_counts':dict(group_counts),
      'declared_group_count':declared,'unused_group_count':unused,'strata':[dict(owner_kind=o,kind=k,mode=m,weighted=w,count=n)for (o,k,m,w),n in sorted(strata.items())],
      'source_mode_counts':[dict(orientation=o,gauge=g,k=k,count=n)for(o,g,k),n in sorted(source_mode.items())],
      'owners':rowmeta,'ordered_row_digest':sha(canonical([[i,v['sha256']]for i,v in rowmeta.items()]))}
    manifest=out/'manifest.json';b=canonical(outdata)+b'\n'
    if verify:
        assert manifest.read_bytes()==b and set(out.glob('owner*.json.gz'))=={out/v['file']for v in rowmeta.values()}
    else:manifest.write_bytes(b)
    print('exact source slots',dict(slot_counts),'used groups',dict(group_counts),'unused',unused,'manifest sha',sha(b),'verified',verify)
    return outdata

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);p.add_argument('--atlas',type=Path,default=ATLAS);p.add_argument('--tag-dir',type=Path,default=TAG_DIR);p.add_argument('--tag-receipt',type=Path,default=TAG_RECEIPT);p.add_argument('--verify',action='store_true');a=p.parse_args();run(a.atlas,a.tag_dir,a.tag_receipt,a.output,a.verify)
