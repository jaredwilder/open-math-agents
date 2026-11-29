from range_jump import root
from pathlib import Path
import sys
limit=int(sys.argv[1]) if len(sys.argv)>1 else 400
chunks=[]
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
hs,size=walk(root);i=finish(root.state,hs,size)
print('chunks',len(chunks),'root',i,'largest',max(c[2] for c in chunks),'maxholes',max(len(c[1]) for c in chunks),flush=True)
def l(a):return '['+', '.join(map(str,a))+']'
def st(s):return f'({l(s[0])}, {l(s[1])}, {s[2]})'
def lemma(i,chunk):
 (x,y,n),hs,_=chunk
 H='['+', '.join(st(chunks[h][0]) for h in hs)+']'
 s=f'theorem fc{i} {{P : Finset ℕ}} {{m : ℕ}} (C : Ctx P m) : St P {l(x)} {l(y)} {n} → False := by\n'
 s+=f'  refine fastChunk C familyTable familyTableValid {H} ?_ 128 {l(x)} {l(y)} {n} ?_\n'
 if hs:
  s+='  · intro X Y N h\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at h\n'
  if len(hs)>1:s+='    rcases h with '+'|'.join('h' for _ in hs)+'\n'
  for h in hs:s+=('    · cases h\n      exact fc' if len(hs)>1 else '    cases h\n    exact fc')+str(h)+' C\n'
 else:s+='  · simp\n'
 s+='  · decide +kernel\n'
 return s
header='import FastRange\nimport FamilyTable\n/-! Complete family-cached residual certificate. -/\nnamespace Core243Residual\nset_option maxHeartbeats 0\nset_option maxRecDepth 16384\n'
end='\nend Core243Residual\n'
Path('FastChunks.lean').write_text(header+'\n'.join(lemma(i,c) for i,c in enumerate(chunks))+f'\n#print axioms fc{i}'+end)
leaf=[i for i,c in enumerate(chunks) if not c[1]]
sample=max(leaf,key=lambda i:chunks[i][2])
print('sample',sample,chunks[sample][2],flush=True)
Path('FastSample.lean').write_text(header+lemma(sample,chunks[sample])+end)
sample2=next(i for i,c in enumerate(chunks) if c[1])
def deps(i):
 return sorted(set([i]+[x for j in chunks[i][1] for x in deps(j)]))
print('hole sample',sample2,'dependencies',len(deps(sample2)),flush=True)
Path('FastHole.lean').write_text(header+'\n'.join(lemma(j,chunks[j]) for j in deps(sample2))+end)
