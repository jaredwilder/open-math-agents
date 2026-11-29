from h3scan import X0,Y0,comp
from collections import Counter
from math import prod
from functools import lru_cache
@lru_cache(maxsize=1000000)
def first(N,d):
 p=((N+1+2*d-1)//(2*d))*2*d-1
 while comp(p) or p==5503:p+=2*d
 return p
@lru_cache(maxsize=100000)
def mersenne(N):
 k=(N+1).bit_length()-1
 if 2**k-1<N:k+=1
 if k>2 and k%2==0:k+=1
 while comp(2**k-1):k+=2
 return 2**k-1
def scan(mode,m=64):
 c=Counter(); M=2**m; maxbits=0
 def visit(X,Y,N,S,Pi,O,j):
  nonlocal maxbits
  while True:
   c['windows']+=1;maxbits=max(maxbits,N.bit_length())
   if 244*S>=486*Pi:c['over']+=1;return
   if N>=5:
    bounds=[first(N,q) if mode>=1 else max(N,2*q-1) for q in O]
    r=first(N,3) if mode>=1 else N
    t=mersenne(N) if mode>=2 else N
    a=prod(p+1 for p in bounds)*(r+1)**j*(t+1)
    b=prod(p-1 for p in bounds)*(r-1)**j*(t-3 if mode<3 else t-2)
    if (M+1)*244*S*a<M*486*Pi*b:c['under']+=1;return
   if N>2**80:return(X,N,j)
   ds=[3**i for i in range(j+1) if 3**i<=N]
   for p in O: ds += [d*p for d in ds if d*p<=N]
   cand=sorted(set(d*2**(N//d).bit_length()-1 for d in ds))
   for p in cand:
    if p+1>=2*N or p in X or p in Y or p==5503 or comp(p):continue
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
for m in [0,1,2,3]:scan(m)
