"""Run the genuine released 97-slot mixed atlas consumer if the native un-factored radius is the first one to finish."""
from pathlib import Path
import hashlib,shutil,subprocess,time
from continue_proofs_dec03 import w,t,e,build,done
while not done('fourier97-release'):
 if done('factored-global97') or done('sparse-global97'):raise SystemExit(0)
 time.sleep(25)
p=w/'.lake/mub6-joint/work/package';d=w/'pursuits/mub6/formalization/joint';m=p/'MUB6Joint/Mixed';chart=t/'independently-mapped-97-chart-rows';chart.mkdir(exist_ok=True)
subprocess.run(['/usr/bin/python3','-B',w/'pursuits/mub6/experiments/export_fourier_chart_rows.py',chart],cwd=w,check=True)
assert len(list(chart.glob('Group*.lean')))==25 and (chart/'Group00.lean').read_bytes()==(d/'MUB6Joint/Mixed/ChartRows/Group00.lean').read_bytes()
for f in chart.glob('Group*.lean'):
 dest=m/'ChartRows'/f.name
 if dest.exists():assert dest.read_bytes()==f.read_bytes()
 else:shutil.copy2(f,dest)
for f in (d/'MUB6Joint/Mixed').glob('*.lean'):
 dest=m/f.name
 if not dest.exists():shutil.copy2(f,dest)
s=t/'FourierCoverage.lean';dest=m/s.name
if dest.exists():assert dest.read_bytes()==s.read_bytes()
else:shutil.copy2(s,dest)
build('fourier97-global',p,['MUB6Joint.Mixed.FourierCoverage'],8)
