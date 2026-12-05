from pathlib import Path
import hashlib,json,os,re,time
p=Path.cwd();q=p/'sc175-color-proof';pref=Path('KernelAtlas/X/SC175/ColorCertificate');flag=p/'color-six-accepted.json';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
while True:
 positives=[x for x in sorted(p.glob('color-sixes-kernel*.exit')) if x.read_text().strip()=='0' and 'Build completed successfully' in x.with_suffix('.log').read_text()]
 if positives:break
 time.sleep(4)
log=positives[-1].with_suffix('.log').read_text()
obj=q/'.lake/build/lib/lean'/pref/'Six.olean';d=json.loads(obj.with_suffix('.trace').read_bytes());assert not d['synthetic']
item=next(x['message'] for x in d['log'] if "no_two_six' depends on axioms:" in x['message']);ax=re.search(r'depends on axioms: \[([^\]]*)\]',item,re.S)
assert ax and set(x.strip() for x in ax[1].split(','))<={'propext','Classical.choice','Quot.sound'}
assert (p/'color-source-rows.exit').read_text().strip()=='0' and (p/'color-numeric-whole.exit').read_text().strip()=='0'
source=q/pref/'Six.lean';report=dict(source_sha256=sha(source),object_sha256=sha(obj),axioms=sorted(x.strip() for x in ax[1].split(',')),release_rows='efc53649b260c988e6292ffc055ab206ad482502404dabbb65daa8cbd2a899d3',modules={})
for tag in ['Pigeon','SourceRows','Whole','Six']:
 file=q/pref/(tag+'.lean');o=q/'.lake/build/lib/lean'/pref/(tag+'.olean');report['modules'][tag]=[sha(file),sha(o)]
tmp=flag.with_suffix('.writing');tmp.write_text(json.dumps(report,indent=2)+'\n');os.replace(tmp,flag)
print('Eligible graph proof',report['source_sha256'],flush=True)
