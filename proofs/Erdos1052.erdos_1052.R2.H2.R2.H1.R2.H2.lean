import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2.H2 := by
  intro c _ _ a S
  dsimp only
  intro _ _ _ _ _ p r _ _ _ h
  exact min_le_iff.mpr h
