import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n p i hi hle h
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hi] using ((Nat.modEq_iff_dvd' hle).2 h).symm
