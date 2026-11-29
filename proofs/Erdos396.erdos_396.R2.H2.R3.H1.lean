import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3.H1 := by
  intro n p j hp hj hlt
  have hpos : 0 < p^j := pow_pos hp.pos _
  have hc : p^j ≤ n%p^j + n%p^j := by
    by_contra hn
    have h := Nat.add_div (a:=n) (b:=n) (c:=p^j) hpos
    simp only [if_neg hn, add_zero] at h
    have heq : (2*n)/p^j = 2*(n/p^j) := by simpa only [two_mul] using h
    omega
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne',
    Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (by omega :
      Nat.log p (n+n) < j+1+Nat.log p (n+n))]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hj,by omega⟩,hc⟩⟩
