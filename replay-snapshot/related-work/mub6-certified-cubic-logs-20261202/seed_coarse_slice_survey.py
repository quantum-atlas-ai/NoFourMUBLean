from pathlib import Path
s=Path('seed_coarse_survey.py').read_text()
s=s.replace('for a in range(n**3):','by_a=[0]*12\nfor a in range(n**3):')
s=s.replace('  counts[i]+=1','  counts[i]+=1\n  if i!=6: by_a[a//144]+=1')
exec(s)
print('per a',by_a)
