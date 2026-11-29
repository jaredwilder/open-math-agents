import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R2
-- Credit: @jaredwilder
-- H2 := (354689).Prime ∧ 354689 % 3 = 2 ∧ 354689 ∣ 16 ^ 17 + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R2.H2 := by
  change (354689).Prime ∧ 354689 % 3 = 2 ∧ 354689 ∣ (16:ℕ)^17+1
  norm_num
