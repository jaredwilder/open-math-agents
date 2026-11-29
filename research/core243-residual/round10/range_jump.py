from functools import lru_cache
from math import prod
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
bad=set(json.load(open('../round9/bad.json')))
# same comp certificate, extend if additional range candidates need it
@lru_cache(None)
def comp(p):
 if p in bad:return True
 if p<2:return False
 if any(p>d and p%d==0 for d in [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]) or (p<2**80 and (pow(2,p-1,p)!=1%p or (p>3 and pow(3,p-1,p)!=1%p) or (p>5 and pow(5,p-1,p)!=1%p))):
  bad.add(p);return True
 return False
def opens(X):return tuple(c for c in X if c!=61 and all((x+1)%c for x in X))
def cut(X,N,O,S,Pi):
 j=next((j for j in range(4) if 3**(j+1)*S%243==0),4);k=len(O)+j
 A=(2**64+1)*244*S;B=2**64*486*Pi
 def low(N):return N>=5 and A*(N+1)**(k+1)<B*(N-1)**k*(N-3)
 if low(N):return N
 if A>=B:raise ValueError('gap')
 # choose cut near exact threshold; monotonically increase until safe
 M=max(N,5,((2*k+4)*A)//(B-A)+4)
 for t in range(128):
  if low(M):return M
  M=max(M+1,M+M//16)
 raise ValueError('cut')
def cands(X,N,M,O,S):
 ds=[]
 for j in range(5):
  z=3**j
  if z*S%243==0:continue
  d=[1]
  for c in reversed(O):d += [c*q for q in d if c*q<=M//z]
  ds.extend(z*q for q in d)
 a=set()
 for d in ds:
  i=max(0,((N+1+d-1)//d-1).bit_length())
  while (p:=d*2**i-1)<M:
   a.add(p); i+=1
 return sorted(a)
@dataclass
class Node:
 state:tuple
 children:tuple=()
 size:int=1
 cost:int=1
c=Counter()
def tree(X,Y,N):
 c['states']+=1
 S=prod(p+1 for p in X);Pi=prod(X);O=opens(X)
 if 244*S>=486*Pi or 5503 in X:
  c['terminal']+=1;return Node((X,Y,N))
 M=cut(X,N,O,S,Pi);cs=cands(X,N,M,O,S);c['candidates']+=len(cs)
 if c['states']>200000:raise ValueError('too many')
 ch=tuple(tree((p,)+X,(),p+1) for p in cs if p and p not in X and p not in Y and not comp(p))
 return Node((X,Y,N),ch,1+sum(a.size for a in ch),len(cs)+1+sum(a.cost for a in ch))
X=(5,7,11,13,19,23,31,61,367);Y=(3,5503)
root=tree(X,Y,3);print(c,root.size,root.cost,len(bad),flush=True)

