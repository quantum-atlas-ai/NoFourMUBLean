"""Re-run the release traversal and compare the source closure with the accepted SC175 decisions."""
from pathlib import Path
import hashlib,json
from continue_proofs_dec03 import t,w,e,build,call
up=t.parent/'mub6-intake-20261201/no-four';py=t.parent/'mub6-t1t3-env-20261201/bin/python';proj=t/'packed-qa'
out=t/'fresh-complete-physical03'
cmd=[e,'run','--no-prepare','--allow-local-heavy','--full-gate','--jobs','1','--lean-threads','1','--memory-budget','2GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800','--',py,'-B',w/'pursuits/mub6/experiments/export_sc175_physical_cell.py',up,out,'--cell','0','3','--explicit-command-import']
call('regenerate-dense03-from-upstream',cmd,proj)
record=json.loads((w/'pursuits/mub6/notes/sc175-cell00-03.json').read_bytes())
for name,digest in record['source_files'].items():assert hashlib.sha256((out/name).read_bytes()).hexdigest()==digest,name
print('All 40 Lean inputs rebuilt directly from the pinned checker and its published packed integer.',flush=True)
