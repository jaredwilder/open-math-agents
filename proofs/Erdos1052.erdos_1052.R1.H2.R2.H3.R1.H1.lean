import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1.H1 := by
  intro n hn hsq
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨r,hr,hdvd⟩ := hsq
  have hrn : r^2 ∣ n := by simpa [sq] using hdvd.trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd)
  have hr2 : r ≠ 2 := by
    rintro rfl
    apply (pow_succ_padicValNat_not_dvd (p := 2) hn.2.ne')
    rw [pow_succ]
    exact Nat.mul_dvd_of_dvd_div pow_padicValNat_dvd ((dvd_mul_right 2 2).trans hdvd)
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, (dvd_pow_self r (by norm_num)).trans hrn, hn.2.ne'⟩, hr2,
    (hr.pow_dvd_iff_le_factorization hn.2.ne').mp hrn⟩
