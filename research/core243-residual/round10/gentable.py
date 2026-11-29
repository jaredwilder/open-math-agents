import json
from pathlib import Path
from math import prod
bad=set(json.load(open('bad.json')))
def comp(p):
 if p in bad:return True
 if p==0:return False
 return any(p>d and p%d==0 for d in [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]) or (p<2**80 and (pow(2,p-1,p)!=1%p or (p>3 and pow(3,p-1,p)!=1%p) or (p>5 and pow(5,p-1,p)!=1%p)))
families=sorted((int(d),int(k)) for d,k in json.load(open('families.json')).items())
rows=[(d,k,[p for i in range(k) if not comp(p:=d*2**i-1)]) for d,k in families]
def row(f):
 d,k,ps=f
 return f'⟨{d}, {k}, [{", ".join(map(str,ps))}]⟩'
def lit(xs):
 if not xs:return 'FT.nil'
 i=len(xs)//2
 return f'(FT.node {lit(xs[:i])} {row(xs[i])} {lit(xs[i+1:])})'
lines=[]
def make(xs):
 if len(xs)<=32:
  name=f'ft{len(lines)}'
  lines.append(f'private def {name} : FT := {lit(xs)}\nprivate theorem {name}v : {name}.valid = true := by decide +kernel\n')
  return name
 i=len(xs)//2
 l=make(xs[:i]);r=make(xs[i+1:]);name=f'ft{len(lines)}'
 lines.append(f'private def {name} : FT := FT.node {l} {row(xs[i])} {r}\nprivate theorem {name}v : {name}.valid = true := by\n  simp only [{name},FT.valid,Bool.and_eq_true]\n  exact ⟨⟨by decide +kernel,{l}v⟩,{r}v⟩\n')
 return name
root=make(rows)
s='import FamilyBase\n/-! Finite compositeness family certificates. -/\nnamespace Core243Residual\nset_option maxHeartbeats 0\nset_option maxRecDepth 16384\n'
s+='\n'.join(lines)+f'\ndef familyTable : FT := {root}\ntheorem familyTableValid : familyTable.valid = true := {root}v\n#print axioms familyTableValid\nend Core243Residual\n'
Path('FamilyTable.lean').write_text(s)
print('rows',len(rows),'survivors',sum(len(r[2]) for r in rows),'defs',len(lines),'source',len(s),flush=True)
