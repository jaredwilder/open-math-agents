import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1.H1 := by
  intro p n hp
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b:=2*n+1) hp (by have := Nat.log_le_self p (n+n); omega),
    Finset.card_filter]
  simp only [← two_mul]
  apply Finset.sum_le_sum
  intro j _
  have hd := Nat.add_div (a:=n) (b:=n) (c:=p^j) (pow_pos hp.pos j)
  have heq : (2*n)/p^j = 2*(n/p^j) +
      if p^j ≤ 2*(n%p^j) then 1 else 0 := by simpa only [two_mul] using hd
  split_ifs with h <;> simp [h] at heq <;> omega
