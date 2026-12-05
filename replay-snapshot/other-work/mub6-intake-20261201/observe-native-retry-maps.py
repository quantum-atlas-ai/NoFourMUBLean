from pathlib import Path
import json,sys,time
pid=int(sys.argv[1]); t=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201')
root=(t/'native-recordfree-retry.target').read_text().strip().rstrip('/')+'/'
expected=set((t/'recordfree-all-mapped-files.txt').read_text().splitlines())
extra=set(); foreign=set(); maximum=0
while Path(f'/proc/{pid}').exists():
    try: mappings=Path(f'/proc/{pid}/maps').read_text().splitlines()
    except FileNotFoundError: break
    names={p[5] for l in mappings if len(p:=l.split(None,5))>5 and p[5].startswith('/')}
    current={n[len(root):] for n in names if n.startswith(root)}
    extra.update(current-expected)
    foreign.update(n for n in names-current if '.olean' in n and not n.startswith(root))
    maximum=max(maximum,len(current))
    doc={'source':'periodic Linux /proc maps snapshots','sampled_utc_seconds':time.time(),
         'maximum_number_of_simultaneous_staged_files_sampled':maximum,
         'sampled_original_logic_mappings_outside_staged_disk':sorted(foreign),
         'additional_staged_files_beyond_first_snapshot':sorted(extra)}
    (t/'native-recordfree-retry-maps.json').write_text(json.dumps(doc,indent=2)+'\n')
    time.sleep(180)
