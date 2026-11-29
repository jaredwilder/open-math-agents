import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1.H1 := by
  intro p n hp
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := 2*n+1) hp (by
      have := Nat.log_le_self p (n+n)
      omega), Finset.card_filter]
  simp only [← two_mul]
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hc
  · have hq : 0 < p^j := pow_pos hp.pos j
    have hdm := Nat.div_add_mod n (p^j)
    have hmul : (2*(n/p^j)+1)*p^j ≤ 2*n := by nlinarith
    have := (Nat.le_div_iff_mul_le hq).mpr hmul
    omega
  · omega
