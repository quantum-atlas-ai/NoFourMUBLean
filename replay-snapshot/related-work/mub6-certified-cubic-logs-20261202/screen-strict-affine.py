import numpy as np
from check_atlas_tangent_norms import read_atlas
from check_seed0_affine_strictness import polynomial,Pair
s=read_atlas()
th=np.array([[float.fromhex(x) for x in r['theta0']] for r in s]);mx=np.array([[float.fromhex(x) for x in r['Mth']] for r in s]).reshape(-1,4,4);r=np.array([float.fromhex(x['r']) for x in s])
def length(l):return np.sqrt(np.sum(l*l,axis=1))
class F:
    def __init__(self,c,l,e):self.c,self.l,self.e=c,l,e
    def __mul__(self,b):
        if not isinstance(b,F):return F(self.c*b,self.l*b,self.e*abs(b))
        rad=(length(self.l)+self.e)*(length(b.l)+b.e)
        return F(self.c*b.c,self.l*b.c[:,None]+b.l*self.c[:,None],abs(self.c)*b.e+abs(b.c)*self.e+rad)
    __rmul__=__mul__
    def __add__(self,b):
        if not isinstance(b,F):return F(self.c+b,self.l,self.e)
        return F(self.c+b.c,self.l+b.l,self.e+b.e)
    __radd__=__add__
    def __neg__(self):return F(-self.c,-self.l,self.e)
    def __sub__(self,b):return self+-b
    def __rsub__(self,b):return -self+b
def check(theta,rad,frame):
    slopes=frame*rad[:,None,None]
    p=[]
    for i in range(4):
        ci=np.cos(theta[:,i]);si=np.sin(theta[:,i]);l=slopes[:,i,:];e=length(l)**2/2
        p.append(Pair(F(ci,-si[:,None]*l,e),F(si,ci[:,None]*l,e)))
    q=polynomial(p);return q.c-length(q.l)-q.e
a=check(th,r,mx)
print('rootpos',np.count_nonzero(a>0),'min',a.min(),'best',a.max())
