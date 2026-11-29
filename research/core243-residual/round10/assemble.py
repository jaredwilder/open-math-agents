from pathlib import Path
import re
mod='R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2'
id=mod[2:].replace('Erdos1052_erdos_1052','Erdos1052.erdos_1052').replace('_R','.R').replace('_H','.H')+'.H3'
parts=['../round9/Residual.lean','FamilyBase.lean','FamilyTable.lean','FastRange.lean','FastChunks.lean','../round9/Bridge.lean']
s='import OMAReductions.'+mod+'\nimport Mathlib.NumberTheory.Fermat\n\n/-! Residual balance: whole-interval support branching, verified odd-part family cache and exact arithmetic gap cutoff. The underlying prime-forest tail estimate uses the merged reduction by @aroth01 and the window-search soundness adapted from @ryansolves CoreHighSearch.lean. The residual target reduction is by @GodParticle72774. This proof adds the exact residual bridge and certified family-cache search. -/\n'
for f in parts:
 p=Path(f).read_text()
 p=re.sub(r'^(import |set_option |#print ).*\n','',p,flags=re.M)
 p=re.sub(r'^(?=(?:private )?(?:theorem|lemma|def|inductive|structure) )','set_option maxHeartbeats 0 in\nset_option maxRecDepth 16384 in\n',p,flags=re.M)
 s+='\n'+p
s+='''\nset_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.'''+mod+'''.H3 := by
  refine ⟨41,?_⟩
  intro b U _ H
  by_contra! hb
  obtain ⟨P,C,st⟩ := Core243Residual.initial b U hb H.1 H.2.2.1 H.2.2.2.2
  exact Core243Residual.fc93 C st
'''
p=Path('official/proofs')/(id+'.lean');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
Path('target.txt').write_text(id)
print(p,len(s))
