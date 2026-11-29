import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3.H1 := by
  intro p n hp
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j hj
  have hd := Nat.add_div (a:=n) (b:=n) (c:=p^j) (pow_pos hp.pos j)
  have heq : (2*n)/p^j = 2*(n/p^j) +
      if p^j ≤ 2*(n%p^j) then 1 else 0 := by
    simpa only [two_mul] using hd
  split_ifs with h <;> simp [h] at heq <;> omega
