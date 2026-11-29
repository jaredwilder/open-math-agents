import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1.H1 := by
  intro n k p hp h
  rw [Nat.descFactorial_eq_prod_range] at h
  obtain ⟨i,hi,hd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp)
    (fun i => n-i)).mp h
  exact ⟨i, by simpa using hi, hd⟩
