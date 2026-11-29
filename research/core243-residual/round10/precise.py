from math import prod
from functools import lru_cache
from collections import Counter
from time import monotonic
from fractions import Fraction as F
@lru_cache(maxsize=500000)
def comp(p):
 return p<2 or any(p>d and p%d==0 for d in [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]) or (p<2**90 and (pow(2,p-1,p)!=1%p or (p>3 and pow(3,p-1,p)!=1%p)))
mers=[2**k-1 for k in range(2,65) if not comp(2**k-1)]
# include every unexcluded Mersenne, not asserting primality
print('mers',mers,flush=True)
cap=2**65-1
def tail(N,X):
 p=[q for q in mers if q>=N and q not in X]
 t=max(N,cap)
 return prod(q+1 for q in p)*(t+1),prod(q-1 for q in p)*(t-3)
@lru_cache(maxsize=100000)
def charge(N,j):
 if not j:return (1,1)
 ps=[]
 for k in range(1,j+1):
  d=3**k;i=max(1,((N+1+d-1)//d-1).bit_length())
  while i<=64:
   p=d*2**i-1
   if not comp(p):
    ps.append(p)
    # j smallest possible distinct roots
    if len(ps)>=j*(j+1):break
   i+=1
 # cap lower than all missing large possible charged roots
 ps += [max(N,2**65-1)]*j
 ps=sorted(ps)[:j]
 return prod(p+1 for p in ps),prod(p-1 for p in ps)
@lru_cache(maxsize=100000)
def first(N,q):
 p=((N+1+2*q-1)//(2*q))*2*q-1
 while comp(p):p+=2*q
 return p
def scan(X0,Y0,e,closed,odd,limit=100000,goal=None,mode=1):
 c=Counter();t=monotonic();A0=3**e+1;B0=2*3**e
 def visit(X,N,S,Pi,O,j):
  c['states']+=1
  if goal in X:c['forced']+=1;return
  if c['states']>limit or monotonic()-t>12:raise RuntimeError('budget')
  if A0*S>=B0*Pi:c['over']+=1;return
  A=(2**64+1)*A0*S;B=2**64*B0*Pi
  def low(N):
   if N<5:return False
   roots=[first(N,q) if mode>=2 else max(N,2*q-1) for q in O]
   u,v=tail(N,X);r,s=charge(N,j)
   return A*prod(p+1 for p in roots)*u*r < B*prod(p-1 for p in roots)*v*s
  if low(N):c['under']+=1;return
  if A>=B:raise ValueError('gap')
  # simple doubling; binary search smaller bound
  M=max(N,5)
  for _ in range(128):
   if low(M):break
   M=2*M-1
  else:raise ValueError('cut')
  lo=N;hi=M
  while lo+1<hi:
   mid=(lo+hi)//2
   if low(mid):hi=mid
   else:lo=mid
  M=hi
  ds=[3**i for i in range(j+1) if 3**i<=M]
  for p in O:ds += [d*p for d in ds if d*p<=M]
  ps=set()
  for d in ds:
   i=max(1,((N+1+d-1)//d-1).bit_length())
   while (p:=d*2**i-1)<M:ps.add(p);i+=1
  c['cands']+=len(ps)
  for p in sorted(ps):
   if p in X or p in Y0 or comp(p):continue
   f=0;u=p+1
   while u%3==0:u//=3;f+=1
   if f>j:continue
   if any((p+1)%q==0 for q in closed):continue
   O1=tuple(q for q in O if (p+1)%q)
   if p not in closed and all((x+1)%p for x in X):O1+=(p,)
   visit((p,)+X,p+1,(p+1)*S,p*Pi,O1,j-f)
 X=tuple(X0);S=prod(p+1 for p in X);Pi=prod(X)
 O=tuple(p for p in X if p not in closed and all((q+1)%p for q in X))
 j=e-(1 if odd else 0);u=S
 while u%3==0:u//=3;j-=1
 try:visit(X,3,S,Pi,O,j);print('closed',goal,dict(c),flush=True)
 except (RuntimeError,ValueError) as e:print('open',goal,dict(c),str(e),flush=True)
if __name__=='__main__':
 print('residual')
 scan([5,7,11,13,19,23,31,61,367],{2,3,5503},5,[61],True,mode=1)
 print('e7 47')
 scan([547,137,23,257,43,11,47,5,7,13,19,31,61],{2,3},7,[257,547],False,mode=1)
