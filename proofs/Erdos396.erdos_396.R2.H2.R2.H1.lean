import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2.H1 := by
  intro n p j hp hj hc
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne',
    Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (by omega :
      Nat.log p (n+n) < j+1+Nat.log p (n+n))]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hj,by omega⟩,by omega⟩⟩
