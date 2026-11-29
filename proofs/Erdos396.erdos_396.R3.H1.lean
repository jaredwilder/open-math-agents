import OMAReductions.R_Erdos396_erdos_396_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3.H1 := by
  intro k n hk h
  have hn : ∀ i ∈ Finset.range (k+1), n-i ≠ 0 := by
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.centralBinom_eq_two_mul_choose]
  apply (Nat.factorization_prime_le_iff_dvd
    (Finset.prod_ne_zero_iff.mpr hn) (Nat.choose_pos (by omega)).ne').1
  intro p hp
  rw [Nat.factorization_prod hn, Finsupp.finsetSum_apply]
  simp_rw [Nat.factorization_def _ hp]
  have hh : padicValNat p ((2*n).choose n) =
      ((Finset.Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n%p^j)).card := by
    rw [← Nat.factorization_def _ hp, two_mul,
      Nat.factorization_choose' (b := 2*n+1) hp (by
        simpa only [two_mul] using (lt_of_le_of_lt (Nat.log_le_self p (2*n)) (Nat.lt_succ_self _)))]
    simp [two_mul]
  rw [hh]
  exact h p hp
