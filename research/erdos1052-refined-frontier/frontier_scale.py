from fractions import Fraction as F
from functools import lru_cache
from math import prod
import time,json,sys
from collections import Counter
LIM=int(sys.argv[1]) if len(sys.argv)>1 else 1048576
SECONDS=int(sys.argv[2]) if len(sys.argv)>2 else 25
FAMILY=int(sys.argv[3]) if len(sys.argv)>3 else 607
seed=(3,5,7,19,31,223)
X=tuple(sorted(seed+((607,) if FAMILY==607 else (991,1783))))
Y=frozenset((991,1783)) if FAMILY==607 else frozenset((607,))
# NOTE: 607 implies NOT (991 and 1783), not each absent; do not exclude either here.
if FAMILY==607:Y=frozenset()
@lru_cache(maxsize=100000)
def opens(X):
 return tuple(x for x in X if not any((q+1)%x==0 for q in X))
@lru_cache(maxsize=100000)
def wt(X):
 return prod((F(q+1,q) for q in X),start=F(1))
@lru_cache(maxsize=500000)
def prime64(n):
 if n<2:return False
 for p in (2,3,5,7,11,13,17,19,23,29,31,37):
  if n%p==0:return n==p
 d=n-1;r=0
 while d%2==0:r+=1;d//=2
 for a in (2,325,9375,28178,450775,9780504,1795265022):
  if a%n==0:continue
  x=pow(a,d,n)
  if x==1 or x==n-1:continue
  for _ in range(r-1):
   x=x*x%n
   if x==n-1:break
  else:return False
 return True
B=2**40
smooth=[]
z=1
while z<B:
 w=2*z
 while w<B:
  q=w-1
  if q>3 and q!=257 and q%3==1 and q%5!=4 and q%7!=6 and prime64(q):smooth.append(q)
  w*=2
 z*=257
smooth.sort()
@lru_cache(maxsize=100000)
def tail(N):
 k=40
 return prod((F(q+1,q-1) for q in smooth if q>=N),start=F(1))*F(2**(k+1),2**(k+1)-k-9)
@lru_cache(maxsize=100000)
def anchor(p,N):
 q=max(N,2*p-1)
 q=(q+1+2*p-1)//(2*p)*(2*p)-1
 while q<B:
  if q%3==1 and q%5!=4 and q%7!=6 and prime64(q):return F(q+1,q-1)
  q+=2*p
 return F(q+1,q-1)
def upper(X,N):
 return wt(X)*prod((anchor(p,N) for p in opens(X)),start=F(1))*tail(N)*(1+F(1,2**256))**2<2
def admissible(q,X,Y):
 return q!=257 and q not in X and q not in Y and prime64(q)
def subsets(xs,cap):
 yield 1
 for i,x in enumerate(xs):
  if x>cap:break
  for d in subsets(xs[i+1:],cap//x):yield x*d
def possible(X,Y,N,M):
 O=opens(X);out=set();j=1
 while j<=N:
  for d in subsets(O,N//j):
   w=j*d
   # q+1 = 2^i*w strictly > N
   q=(w<<((N//w).bit_length()))-1
   if N<=q<M and admissible(q,X,Y):out.add(q)
  j*=257
 return min(out) if out else None
stats=Counter(); survivors=[];start=time.monotonic()
def run(X,Y,N):
 stats['nodes']+=1
 if stats['nodes']%128==0 and time.monotonic()-start>SECONDS:raise TimeoutError
 if wt(X)>=2:stats['over']+=1;return
 if upper(X,N):stats['under']+=1;return
 if N>=LIM:
  stats['limit']+=1
  if len(survivors)<20:survivors.append(dict(X=X,Y=sorted(Y),N=N,ratio=str(wt(X)),open=opens(X)))
  return
 M=min(2*N-1,LIM)
 p=possible(X,Y,N,M)
 if p is None:
  stats['skip']+=1;run(X,Y,M)
 else:
  stats['split']+=1
  run(tuple(sorted(X+(p,))),Y,p+1)
  run(X,Y|{p},p+1)
complete=True
try:run(X,Y,477)
except TimeoutError:complete=False
print(json.dumps(dict(family=FAMILY,cap=LIM,complete=complete and not stats['limit'],stats=stats,survivors=survivors,seconds=time.monotonic()-start)))
