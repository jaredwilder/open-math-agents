from functools import lru_cache
from collections import Counter
from math import prod
from dataclasses import dataclass
import sys,json
sys.setrecursionlimit(20000)
bad=set()
@lru_cache(maxsize=None)
def comp0(p):
 if p==0:return True
 if any(p>d and p%d==0 for d in [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]):return True
 return p<2**80 and (pow(2,p-1,p)!=1%p or (p>3 and pow(3,p-1,p)!=1%p) or (p>5 and pow(5,p-1,p)!=1%p))
def comp(p):
 r=comp0(p)
 if r and p:bad.add(p)
 return r
def opens(X):return tuple(c for c in X if c!=61 and all((x+1)%c for x in X))
@lru_cache(maxsize=200000)
def cand(O,S,N):
 ds=[]
 for j in range(5):
  z=3**j
  if z*S%243==0:continue
  d=[1]
  for c in reversed(O):d+= [c*q for q in d if c*q<=N//z]
  ds.extend(z*q for q in d)
 return tuple(sorted({d*2**(N//d).bit_length()-1 for d in ds if d<=N and d*2**(N//d).bit_length()<2*N}))
@dataclass
class Node:
 state: tuple
 children: tuple=()
 size: int=1
def tree(X,Y,N,O,S,Pi,l):
 if 244*S>=486*Pi or 5503 in X:return Node((X,Y,N))
 j=next((j for j in range(4) if 3**(j+1)*S%243==0),4); k=len(O)+j
 if N>=5 and (2**64+1)*244*S*(N+1)**(k+1)<2**64*486*Pi*(N-1)**k*(N-3):return Node((X,Y,N))
 if N>2**80:raise ValueError((X,Y,N))
 v=next((v for v in l if v and v not in X and v not in Y and not comp(v)),None)
 if v is None:
  new=2*N-1
  child=tree(X,Y,new,O,S,Pi,cand(O,S,new))
  return Node((X,Y,N),(child,),1+child.size)
 xx=(v,)+X;oo=opens(xx);ss=S*(v+1);pp=Pi*v
 a=tree(xx,(),v+1,oo,ss,pp,cand(oo,ss,v+1))
 b=tree(X,(v,)+Y,N,O,S,Pi,tuple(x for x in l if x!=v))
 return Node((X,Y,N),(a,b),1+a.size+b.size)
X=(5,7,11,13,19,23,31,61,367);Y=(3,5503);N=3
S=prod(p+1 for p in X);Pi=prod(X);O=opens(X)
root=tree(X,Y,N,O,S,Pi,cand(O,S,N))
print('nodes',root.size,'comp cache',comp0.cache_info(),flush=True)
json.dump(sorted(bad),open('bad.json','w'))
limit=int(sys.argv[1]) if len(sys.argv)>1 else 700
chunks=[]
# cut at child with large subtree and group remainder. Each chunk small; use complete subtree holes.
def partition(n):
 def finish(state,holes,size):
  i=len(chunks);chunks.append((state,holes,size));return i
 def walk(q):
  children=[(c,walk(c)) for c in q.children]
  size=1+sum(s for c,(hs,s) in children)
  hs=[]
  while size>limit:
   j=max(range(len(children)),key=lambda i:children[i][1][1])
   c,(ch,cs)=children.pop(j)
   if cs==1:raise ValueError('tiny')
   i=finish(c.state,ch,cs);hs.append(i);size-=cs-1
  for c,(ch,cs) in children:hs+=ch
  return hs,size
 hs,size=walk(n)
 return finish(n.state,hs,size)
i=partition(root)
print('chunks',len(chunks),'root',i,'largest',max(c[2] for c in chunks),'maxholes',max(len(c[1]) for c in chunks),flush=True)
json.dump(chunks,open('chunks.json','w'))
def l(a):return '['+', '.join(map(str,a))+']'
def st(s):return f'({l(s[0])}, {l(s[1])}, {s[2]})'
def lemma(i,chunk):
 (x,y,n),hs,_=chunk
 H='['+', '.join(st(chunks[h][0]) for h in hs)+']'
 s=f'private theorem chunk{i} {{P : Finset ℕ}} {{m : ℕ}} (C : Ctx P m) : St P {l(x)} {l(y)} {n} → False := by\n'
 s+=f'  apply chunk_sound C {H} ?_ 2048 {l(x)} {l(y)} {n} (by decide)\n'
 if hs:
  s+='  · intro X Y N h\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at h\n'
  if len(hs)==1:s+='    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj\n'
  else:s+='    rcases h with '+ '|'.join('h' for _ in hs)+'\n'
  # simple rfl pattern via rcases equalities using rfl
  if len(hs)==1:
   s=s[:s.rfind('    obtain')]+f'    cases h\n    exact chunk{hs[0]} C\n'
  else:
   for h in hs:s+=f'    · cases h\n      exact chunk{h} C\n'
 else:s+='  · simp\n'
 s+='  · decide +kernel\n'
 return s
header='import Residual\n/-! Partitioned residual certificate. -/\nnamespace Core243Residual\nset_option maxHeartbeats 0\nset_option maxRecDepth 16384\n'
open('Chunks.lean','w').write(header+'\n'.join(lemma(i,c) for i,c in enumerate(chunks))+f'\n#print axioms chunk{i}\nend Core243Residual\n')
# standalone first and largest leaf chunks for speed measurement
leaf=[i for i,c in enumerate(chunks) if not c[1]]
sample=max(leaf,key=lambda i:chunks[i][2])
print('sample',sample,chunks[sample][2],flush=True)
open('Sample.lean','w').write(header+lemma(sample,chunks[sample])+'\nend Core243Residual\n')
