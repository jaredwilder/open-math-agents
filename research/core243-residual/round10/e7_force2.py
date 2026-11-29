from math import prod
from functools import lru_cache
from collections import Counter
from time import monotonic
@lru_cache(maxsize=500000)
def comp(p):
 return p<2 or any(p>d and p%d==0 for d in [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]) or (p<2**90 and (pow(2,p-1,p)!=1%p or (p>3 and pow(3,p-1,p)!=1%p)))
def scan(X0,Y0,limit=100000,goal=None):
 c=Counter();t=monotonic()
 def visit(X,N,S,Pi,O,j):
  c['states']+=1
  if goal in X:c['forced']+=1;return
  if c['states']>limit or monotonic()-t>9:raise RuntimeError('budget')
  if 2188*S>=4374*Pi:c['over']+=1;return
  k=len(O)+j;A=(2**64+1)*2188*S;B=2**64*4374*Pi
  def low(N):return N>=5 and A*(N+1)**(k+1)<B*(N-1)**k*(N-3)
  if low(N):c['under']+=1;return
  if A>=B:raise ValueError('gap')
  M=max(N,5,((2*k+4)*A)//(B-A)+4)
  for _ in range(128):
   if low(M):break
   M=max(M+1,M+M//16)
  else:raise ValueError('cut')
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
   if any((p+1)%q==0 for q in [257,547]):continue
   O1=tuple(q for q in O if (p+1)%q)
   if p not in (257,547) and all((x+1)%p for x in X):O1+=(p,)
   visit((p,)+X,p+1,(p+1)*S,p*Pi,O1,j-f)
 X=tuple(X0);S=prod(p+1 for p in X);Pi=prod(X)
 O=tuple(p for p in X if p not in (257,547) and all((q+1)%p for q in X))
 j=7;u=S
 while u%3==0:u//=3;j-=1
 try:visit(X,3,S,Pi,O,j);print('closed',goal,X0,dict(c),flush=True)
 except (RuntimeError,ValueError) as e:print('open',goal,X0,dict(c),str(e),flush=True)


base=[547,137,23,257,43,11,47,5,7,13,19,31]
for p in [37,61,67,73,127,191,193,223,367]:scan(base,{2,3},goal=p,limit=30000)
