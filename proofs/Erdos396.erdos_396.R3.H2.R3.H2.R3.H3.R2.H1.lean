import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2

/- Kummer: a carry at digit position j (p^j ≤ 2(n mod p^j)) makes the p-adic valuation of C(2n,n) positive. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2.H1 := by
  intro n p j hp hj hc
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  have hn : (n+n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [hp.dvd_iff_one_le_factorization hn,
    Nat.factorization_choose' (b:=Nat.log p (n+n)+j+1) hp (by omega),
    Finset.one_le_card]
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj,by omega⟩, ?_⟩⟩
  simpa only [two_mul] using hc
