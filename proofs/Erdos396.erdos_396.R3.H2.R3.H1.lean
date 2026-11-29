import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3.H1 := by
  intro p n hp
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  have hz : 0 < p^j := pow_pos hp.pos j
  have h2n : 2*n = 2*(n%p^j)+p^j*(2*(n/p^j)) := by
    nlinarith [Nat.mod_add_div n (p^j)]
  have hdiv : 2*n/p^j = 2*(n%p^j)/p^j + 2*(n/p^j) := by
    rw [h2n, Nat.add_mul_div_left _ _ hz]
  rw [hdiv, Nat.add_sub_cancel]
  split_ifs with hc
  · have : 2*(n%p^j)/p^j < 2 :=
      (Nat.div_lt_iff_lt_mul hz).mpr (by have := Nat.mod_lt n hz; omega)
    omega
  · exact (Nat.div_eq_of_lt (by omega : 2*(n%p^j) < p^j)).le
