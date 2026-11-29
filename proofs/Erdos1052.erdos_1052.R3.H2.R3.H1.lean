import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3
import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

-- Credit: @jaredwilder

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3.H1 := by
  intro n h
  exact ⟨(OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h).1,
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h⟩
