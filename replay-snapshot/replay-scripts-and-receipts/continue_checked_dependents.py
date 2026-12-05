from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
import os,sys,time,traceback,json
from continue_proofs_dec03 import script, build, w, q, r, t, e
py=t.parent/'mub6-t1t3-env-20261201/bin/python';up=t.parent/'mub6-intake-20261201/no-four'
def physical_first():
 while not (t/'collect-complete-first-edges.exit').exists():time.sleep(30)
 assert (t/'collect-complete-first-edges.exit').read_text().strip()=='0'
 # The original last batch is now independent of Tao. Read its new authenticated exit under its actual key.
 text=(t/'first_physical_graph.py').read_text().replace("marker=t/'tao023-graph034.exit'", "marker=t/'first-graph034-resumed.exit'")
 name='first_physical_after_allrows';(t/(name+'.py')).write_text(text);script('run-final-first-graph-after-allrows',name,w,r,t,e)
def raw_fourier():
 # If the factored native route is rejected by Lean, retry the original unchanged geometry.
 script('original-continuation-available','retained_original_fourier_route',w,t,e)
 if (t/'sc175-bounded-all.exit').exists() and (t/'sc175-bounded-all.exit').read_text().strip()=='0':
  script('continue-original-97','drive_after_repaired_group00',w,q,t,e)
jobs=[('sc-short-receipts','extend_short_physical_ledger',[w,t,up],py),
      ('first-tree-receipts','keep_seed_tree_receipts',[w,q,t,e],sys.executable),
      ('first-source-endpoint','complete_first_seed',[q,r,t,e],sys.executable),
      ('tao-source-endpoint','complete_tao',[r,w,t,e],sys.executable),
      ('later-boundary-spheres','resume_boundary_caps',[w,r,t,e],sys.executable),
      ('t0-native-caps','continue_pilot_transfers',[w,t,e],sys.executable),
      ('pilot-chart-frame','generalize_frame_budget',[w,t,e],sys.executable),
      ('pilot-two-centers','pilot_center_certificates',[w,t,e],py),
      ('pilot-signed-germs','pilot_oriented_germs',[w,t,e],sys.executable),
      ('actual-double-joint-pair','check_double_joint_pair',[w,t,e],sys.executable),
      ('first-sc-edge-row','sc175_first_physical_row',[t,e],sys.executable)]
with ThreadPoolExecutor(max_workers=len(jobs)+2) as pool:
 futures={pool.submit(script,k,n,*args,python=python):k for k,n,args,python in jobs}
 futures.update({pool.submit(physical_first):'first physical graph',pool.submit(raw_fourier):'original Fourier alternative'})
 for f in as_completed(futures):
  try:f.result()
  except Exception:print(futures[f],traceback.format_exc(),flush=True)
