from pathlib import Path
import json
s=Path('Residual.lean').read_text()
a=s.index('def comp');b=s.index('/-- The open members',a)
old=s[a:b].replace('def comp','def trialComp')
t='''inductive CT where
  | nil
  | node (l : CT) (p : ℕ) (r : CT)
def CT.has : CT → ℕ → Bool
  | .nil, _ => false
  | .node l p r, v => if v == p then true else if Nat.blt v p then l.has v else r.has v
def CT.valid : CT → Bool
  | .nil => true
  | .node l p r => trialComp p && l.valid && r.valid

theorem CT.has_sound : ∀ t : CT, t.valid = true → ∀ v, t.has v = true → trialComp v = true := by
  intro t
  induction t with
  | nil => simp [CT.has]
  | node l p r ihl ihr =>
    intro h v hv
    simp only [CT.valid,Bool.and_eq_true] at h
    unfold CT.has at hv
    split at hv
    · rename_i he
      have e : v = p := beq_iff_eq.mp he
      exact e ▸ h.1.1
    · split at hv
      · exact ihl h.1.2 v hv
      · exact ihr h.2 v hv

'''
bad=json.load(open('bad.json'))
defs=[]; proofs=[]
def literal(xs):
 if not xs:return 'CT.nil'
 n=len(xs)//2
 return f'(CT.node {literal(xs[:n])} {xs[n]} {literal(xs[n+1:])})'
def make(xs):
 i=len(defs)
 if len(xs)<=64:
  n=f'ct{i}';defs.append(f'private def {n} : CT := {literal(xs)}\n')
  proofs.append(f'private theorem {n}v : {n}.valid = true := by decide +kernel\n')
  return n
 n=len(xs)//2;l=make(xs[:n]);r=make(xs[n+1:]);name=f'ct{len(defs)}'
 defs.append(f'private def {name} : CT := CT.node {l} {xs[n]} {r}\n')
 proofs.append(f'private theorem {name}v : {name}.valid = true := by\n  simp only [{name},CT.valid,Bool.and_eq_true]\n  exact ⟨⟨by decide +kernel,{l}v⟩,{r}v⟩\n')
 return name
root=make(bad)
s=s[:a]+old+t+'\n'.join(defs)+'\n'.join(proofs)+f'\ndef comp (v : ℕ) : Bool := {root}.has v\n\n'+s[b:]
a=s.index('theorem not_comp');b=s.index('theorem minOpt_none',a)
old=s[a:b].replace('theorem not_comp','theorem trial_not_comp').replace('comp p = false','trialComp p = false').replace('unfold comp','unfold trialComp')
s=s[:a]+old+f'''theorem not_comp {{p : ℕ}} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  cases h : comp p
  · rfl
  · have ht := CT.has_sound {root} {root}v p h
    rw [trial_not_comp hp hp2] at ht
    contradiction

'''+s[b:]
Path('ResidualTable.lean').write_text(s)
print('bad',len(bad),'tree defs',len(defs),'source',len(s))
