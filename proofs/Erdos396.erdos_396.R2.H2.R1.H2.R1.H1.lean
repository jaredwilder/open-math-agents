import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1.H1 := by
  intro n p i hp hn h
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hp] using ((Nat.modEq_iff_dvd' hn).2 h).symm
