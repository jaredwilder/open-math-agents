import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1.H2 := by
  intro k k' n hk hfull p hp
  exact (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans (hfull p hp)
