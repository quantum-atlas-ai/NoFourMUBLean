from itertools import product
from collections import Counter
from math import prod

cos2 = [2,1,-1,-2,-1,1]
one = [1]*6
ev = [one,cos2,[0,1,1,0,-1,-1],[2,-1,-1,2,-1,-1],[0,1,-1,0,1,-1],[1,-1,1,-1,1,-1]]
freq = [0,1,1,2,2,3]
ix=list(product(range(6),repeat=2))
mode=[[ev[a][j]*ev[b][k] for j,k in ix] for a,b in ix]
norm=[sum(v*v for v in row) for row in mode]
lam=[12-6*cos2[(freq[a]*freq[b])%6] for a,b in ix]
# OutNorm^2 = one contribution per unordered pair of rows.
G=[[sum(((a==i)-(b==i))*((a==k)-(b==k))*cos2[((a-b)*(j-l))%6] for a in range(6) for b in range(a+1,6)) for k,l in ix] for i,j in ix]
for p,(i,j) in enumerate(ix):
 for q,(k,l) in enumerate(ix):
  closed=(10 if j==l else -2) if i==k else -cos2[((i-k)*(j-l))%6]
  assert G[p][q]==closed
  assert 144*G[p][q]==sum((144//u)*t*row[p]*row[q] for u,t,row in zip(norm,lam,mode))
  assert 144*(p==q)==sum((144//u)*row[p]*row[q] for u,row in zip(norm,mode))
  assert 144*(G[p][q]-6*(p==q))==sum((144//u)*(t-6)*row[p]*row[q] for u,t,row in zip(norm,lam,mode))
print('Verified two exact 36-by-36 integer resolutions and all 1296 Gram entries, eigenvalues of 2 JᵀJ:',sorted(Counter(lam).items()))
