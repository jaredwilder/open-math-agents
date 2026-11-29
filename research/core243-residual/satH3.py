from functools import lru_cache
from collections import Counter
from math import prod
from fractions import Fraction as F
from saturated import comp
X0=[5,7,11,13,19,23,31,61,367]
Y0={3,5503}
def canseed(q,X):
 if q in (19,61):return False
 return q%8 in (1,3) and not any((p+1)%q==0 for p in X)
def satkill(X,j):
 if j:return False
 for p in X:
  if p%3!=2:continue
  if p%8==3 and canseed(p,X):return False
  ps=[q for q in X if (q+1)%p==0]
  if not ps:return False
  if any(q%8==3 and canseed(q,X) for q in ps):return False
 return True
def scan(mode, m=64):
 c=Counter(); M=2**m;maxbits=0
 def visit(X,Y,N,S,Pi,O,j):
  nonlocal maxbits
  while True:
   c['windows']+=1;maxbits=max(maxbits,N.bit_length())
   if satkill(X,j):c['sat']+=1;return
   if 244*S>=486*Pi:c['over']+=1;return
   k=len(O)+j
   if N>=5:
    if mode>=1:
     # Every open c can support at most one root of a residual path, and the root is >= max(N,2*c-1).
     bounds=[max(N,2*q-1) for q in O]
     a=prod(p+1 for p in bounds)*(N+1)**(j+1)
     b=prod(p-1 for p in bounds)*(N-1)**j*(N-3)
    else:
     a=(N+1)**(k+1);b=(N-1)**k*(N-3)
    if (M+1)*244*S*a<M*486*Pi*b:c['under']+=1;return
   if N>2**80:return(X,N,j)
   ds=[3**i for i in range(j+1) if 3**i<=N]
   for p in O:ds += [d*p for d in ds if d*p<=N]
   cand=sorted(set(d*2**(N//d).bit_length()-1 for d in ds))
   for p in cand:
    if p+1>=2*N or p in X or p in Y or (mode>=2 and p==5503) or comp(p):continue
    f=0;u=p+1
    while u%3==0:u//=3;f+=1
    if f>j:continue
    O1=tuple(q for q in O if (p+1)%q)
    if p!=61 and all((x+1)%p for x in X):O1+=(p,)
    c['branches']+=1
    r=visit((p,)+X,frozenset(),p+1,(p+1)*S,p*Pi,O1,j-f)
    if r:return r
    Y=Y|{p}
   N=2*N-1
 X=tuple(X0);S=prod(p+1 for p in X);Pi=prod(X)
 O=tuple(p for p in X if p!=61 and all((q+1)%p for q in X))
 r=visit(X,frozenset(Y0),3,S,Pi,O,1)
 print(mode,dict(c),maxbits,r,flush=True)
if __name__=='__main__':
 for m in [2]:scan(m)
