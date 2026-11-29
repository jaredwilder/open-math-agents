from math import prod
from functools import lru_cache
from collections import Counter
from time import monotonic
@lru_cache(maxsize=500000)
def comp(p):
 return p<2 or any(p>d and p%d==0 for d in [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]) or (p<2**80 and (pow(2,p-1,p)!=1%p or (p>3 and pow(3,p-1,p)!=1%p) or (p>5 and pow(5,p-1,p)!=1%p)))
def z(p):return p%3==2 and p%2097152==1
def scan(mode,limit=300000):
 c=Counter();t=monotonic()
 def visit(X,N,S,Pi,O,j,hasz):
  c['states']+=1
  if c['states']>limit or monotonic()-t>15:raise RuntimeError('budget')
  if 244*S>=486*Pi:c['over']+=1;return
  if not hasz and not j:c['reserve']+=1;return
  A=(2**262+1)*244*S;B=2**262*486*Pi
  def low(N):
   if N<5:return False
   k=len(O)+j
   if mode and not hasz:
    k-=1;r=max(N,2097153)
    return A*(N+1)**(k+1)*(r+1)<B*(N-1)**k*(N-3)*(r-1)
   return A*(N+1)**(k+1)<B*(N-1)**k*(N-3)
  if low(N):c['under']+=1;return
  if A>=B:raise ValueError('gap')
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
   if p in X or p==3 or comp(p):continue
   f=0;u=p+1
   while u%3==0:u//=3;f+=1
   if f>j or (mode and not hasz and not z(p) and f>=j):continue
   if (p+1)%61==0:continue
   O1=tuple(q for q in O if (p+1)%q)
   if p!=61 and all((x+1)%p for x in X):O1+=(p,)
   visit((p,)+X,p+1,(p+1)*S,p*Pi,O1,j-f,hasz or z(p))
 X=(5,7,19,31,61);S=prod(p+1 for p in X);Pi=prod(X)
 O=tuple(p for p in X if p!=61 and all((q+1)%p for q in X))
 j=5;u=S
 while u%3==0:u//=3;j-=1
 try:visit(X,3,S,Pi,O,j,False);print('closed',mode,dict(c),flush=True)
 except (RuntimeError,ValueError) as e:print('open',mode,dict(c),str(e),flush=True)
for mode in [0,1]:scan(mode)
