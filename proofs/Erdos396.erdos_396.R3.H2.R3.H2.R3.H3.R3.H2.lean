import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3.H2 := by
  intro m p hm hp hmp
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have := (hp.dvd_factorial).1 (hd.trans
    ⟨(m-9).factorial, by simpa only [mul_comm] using (Nat.factorial_mul_descFactorial hm).symm⟩)
  omega
