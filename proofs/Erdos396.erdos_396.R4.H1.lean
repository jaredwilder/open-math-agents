import OMAReductions.R_Erdos396_erdos_396_R4

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4.H1 :=
  fun p a n hp h =>
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
      (h.trans (Nat.succ_dvd_centralBinom n))
